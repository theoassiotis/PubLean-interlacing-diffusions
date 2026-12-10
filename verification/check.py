"""Validate source inventory, pinned local dependencies and statement interfaces."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
import subprocess
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}

def load(name):
    return json.loads((ROOT/name).read_text())

def payload():
    return {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
            if p.is_file() and not any(t in {'.lake','.git','__pycache__'} for t in p.relative_to(ROOT).parts)}

def validate():
    self_test()
    expected = {}
    for line in (ROOT/'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        p = ROOT/name
        assert re.fullmatch('[0-9a-f]{64}', digest)
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    assert payload() == set(expected)|{'verification/files.sha256'}, 'File inventory differs'
    assert not (ROOT/'.github').exists()
    for p in ROOT.rglob('*'):
        if any(part in {'.lake', '.git', '__pycache__'} for part in p.relative_to(ROOT).parts):
            continue
        assert not p.is_symlink(), p
    contracts = load('verification/lean-sources.json')
    for path, rec in contracts.items():
        assert token_hash((ROOT/path).read_text()) == rec['executable_token_sha256'], path
    holes = []
    modules = {}
    for p in ROOT.rglob('*.lean'):
        rel = p.relative_to(ROOT)
        if any(x in {'.lake','.git'} for x in rel.parts): continue
        if rel.parts[0] == 'verification': continue
        parts = rel.parts[2:] if rel.parts[0] == 'vendor' else rel.parts[1:] if rel.parts[0] == 'comparators' else rel.parts
        name = '.'.join(parts)[:-5]
        assert name not in modules, name
        modules[name] = p
        text = p.read_text()
        for kind, token in spans(text):
            if kind == 'identifier' and token in {'sorry','admit','axiom'}:
                holes.append((rel.as_posix(), token))
    assert len(holes) == 48 and all('/Challenge.lean' in p and t=='sorry' for p,t in holes), holes
    # Import closure is checked against included sources or locked public sources.
    external = {p['name']: p for p in load('lake-manifest.json')['packages'] if p['type']=='git'}
    local = {p['name']:p['dir'] for p in load('lake-manifest.json')['packages'] if p['type']=='path'}
    assert local == {n:'vendor/'+n for n in ['laguerrePilot','matrixBougerol','cauchyMoments']}
    for config in [Path('lakefile.toml'),*[Path(d)/'lakefile.toml' for d in local.values()]]:
        root = config.parent
        cfg = tomllib.loads((ROOT/config).read_text())
        lock = load(root/'lake-manifest.json')
        for req in cfg['require']:
            if req['name'] in local:
                assert (ROOT/root/req['path']).resolve() == (ROOT/local[req['name']]).resolve(), req
                assert 'git' not in req
            else:
                assert req['git'] == external[req['name']]['url'] and req['rev'] == external[req['name']]['rev']
        for p in lock['packages']:
            if p['type']=='git':
                assert p['rev'] == external[p['name']]['rev'] and re.fullmatch('[0-9a-f]{40}',p['rev'])
                assert p['url'].split('/')[3] in {'leanprover','leanprover-community'}
            else:
                assert p['type']=='path' and (ROOT/root/p['dir']).resolve()==(ROOT/local[p['name']]).resolve()
    unresolved = []
    public_prefixes = {'Mathlib','Batteries','Aesop','Qq','Lean','Init','Std','Lake','Plausible','ProofWidgets','ImportGraph','LeanSearchClient','Cli','LeanExport'}
    for name, p in modules.items():
        # All shipped imports use one module per import line.
        code = ''.join(t if k!='comment' else ' ' for k,t in spans(p.read_text()))
        for imported in re.findall(r'(?m)^\s*(?:public |private |meta )*import\s+([\w.]+)', code):
            if imported not in modules and imported.split('.')[0] not in public_prefixes:
                unresolved.append((name, imported))
    assert not unresolved, unresolved
    names = set()
    for entry in load('verification/statements.json')['statements']:
        name = entry['declaration']; assert name not in names; names.add(name)
        text = (ROOT/entry['challenge']).read_text()
        start = re.search(r'(?m)^theorem (?:[\w]+\.)*'+re.escape(name.split('.')[-1])+r'\b', text).start()
        finish = text.index(':= by\n  sorry', start)
        assert token_hash(text[start:finish].rstrip()) == entry['signature_token_sha256'], name
    configured = set()
    for p in (ROOT/'comparators/configs').glob('*.json'):
        cfg = json.loads(p.read_text())
        assert set(cfg['permitted_axioms']) == ALLOWED and not cfg.get('definition_names')
        assert not configured.intersection(cfg['theorem_names'])
        configured.update(cfg['theorem_names'])
        assert cfg['challenge_module'] in modules and cfg['solution_module'] in modules
    assert names == configured and len(names)==48
    for p in ROOT.rglob('*.md'):
        if any(t in {'.lake','.git'} for t in p.relative_to(ROOT).parts): continue
        for link in re.findall(r'\]\(([^\s)]+)\)', p.read_text()):
            if link.startswith(('http:', 'https:', '#')): continue
            assert (p.parent/link.split('#')[0]).exists(), (p,link)
    forbidden = re.compile(r'/workspace/|/home/|github\.com/theoassiotis/lean-|github_pat_|gh[pousr]_[A-Za-z0-9]{20,}|\b(?:Codex|ChatGPT|TODO|FIXME)\b|\b(?:agent|skills?)\b',re.I)
    for name in payload():
        p=ROOT/name
        if p.suffix in {'.gz'}: continue
        # Do not treat the scanner's pattern literals as release content findings.
        if name=='verification/check.py': continue
        text=p.read_text()
        assert not forbidden.search(text), name
    print(f'PASS: {len(expected)} file hashes; {len(contracts)} mathematical Lean token contracts; {len(names)} exact statement signatures; 48 isolated challenge holes.')
    print(f'PASS: {len(modules)} local modules; static import closure; three bundled companion libraries; exact public dependency pins; documentation links and content checks.')

def axiom_log(path):
    required={s['declaration'] for s in load('verification/statements.json')['statements']}
    reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",Path(path).read_text(),re.S)
    found=set()
    for name, raw in reports:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= ALLOWED, name
        found.add(name)
    assert required <= found, sorted(required-found)
    print('PASS: all 48 transitive axiom reports use only permitted axioms.')

def dependency_checkouts():
    for package in load('lake-manifest.json')['packages']:
        if package['type'] != 'git': continue
        path = ROOT/'.lake/packages'/package['name']
        actual = subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
        assert actual == package['rev'], package['name']
        dirty = subprocess.check_output(['git','-C',str(path),'status','--porcelain','--untracked-files=no'],text=True)
        assert not dirty, package['name']
    print('PASS: fetched public dependency revisions and tracked source cleanliness.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    parser.add_argument('--dependency-checkouts', action='store_true')
    args=parser.parse_args()
    validate()
    if args.axiom_log: axiom_log(args.axiom_log)
    if args.dependency_checkouts: dependency_checkouts()
