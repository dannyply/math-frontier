"""Compile the extension against the original supplement's fresh replay directory."""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[3]
def require(ok, description):
    if not ok:
        raise ValueError(description)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def closure():
    modules = {}
    def visit(name):
        if name in modules:
            return
        path = here / (name.replace('.', '/') + '.lean')
        if not path.exists():
            require(name.startswith('Mathlib') or (here.parent/(name+'.lean')).is_file() or
                    name in public, 'unexpected import '+name)
            return
        for dep in re.findall(r'^\s*(?:public )?import (\S+)', path.read_text(), re.M):
            visit(dep)
        modules[name] = path
    visit('AllWidths')
    require(set(modules.values()) == set(here.rglob('*.lean')), 'unexpected sources')
    require(len(modules) == 61, 'expected 46 arithmetic files and 15 extension modules')
    return modules

public = ['JocelynWorkspace.Erdos137.WidthThree.CompleteClosure',
          'JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure']
def replay(base):
    base = base.resolve(strict=True)
    build = Path(tempfile.mkdtemp(prefix='extension-', dir=base))
    print('Extension build:', build, flush=True)
    lib = root/'.lake/build/lib/lean'
    lean = Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1/bin/lean'
    for src in here.parent.glob('*.lean'):
        require(sha(src)==sha(base/src.name) and (base/src.with_suffix('.olean').name).is_file(),
                'run supplementary/replay.sh first, missing or stale '+src.name)
    for name in public:
        rel = Path(name.replace('.','/')+'.olean')
        (build/rel).parent.mkdir(parents=True,exist_ok=True)
        (build/rel).symlink_to((lib/rel).resolve(strict=True))
    libs = [build, base, *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)))
    modules = closure()
    sources = {str(p.relative_to(here)):sha(p) for p in modules.values()}
    reports = {}
    for i,(mod,src) in enumerate(modules.items(),1):
        rel = src.relative_to(here)
        obj = (build/rel).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        print(i,mod,flush=True)
        log = obj.with_suffix('.log')
        r = subprocess.run([lean,'-j','2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
            '-DwarningAsError=true','-o',obj,rel], cwd=here, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log.write_text(r.stdout)
        require(r.returncode==0 and 'declaration uses ' not in r.stdout,mod+' '+r.stdout[:900])
        require(sha(src)==sources[str(rel)], 'source changed during build')
        for name,ax in re.findall(r"'(E137Cert\.[^']+)' depends on axioms: \[(.*?)\]",r.stdout):
            deps = sorted(ax.split(', '))
            require(set(deps) <= {'propext','Classical.choice','Quot.sound'}, name)
            reports[name] = deps
    expect = ['arithmetic_lower','arithmetic_odd','all_widths','Coverage.enough',
              'Assembly.statement','KernelFilter.all_safe','Bands.large','InfiniteTail.contradiction']
    require(all('E137Cert.'+n in reports for n in expect),'missing axiom reports')
    bad = build/'ReducedFilter.lean'
    bad.write_text('import Production\nopen E137Cert.KernelFilter\nset_option maxRecDepth 8192\n'
                   'example : valid { f0 with keep := f0.keep.tail } = true := by decide +kernel\n')
    r = subprocess.run([lean,'-j','2',bad.name],cwd=build,env=env,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (build/'ReducedFilter.log').write_text(r.stdout)
    require(r.returncode!=0 and 'is false' in r.stdout and 'Tactic ' in r.stdout,'negative control failed')
    receipt = dict(scope='Conditional proof with explicit hypotheses. No search replay or statement comparison.',
                   source_sha256=sources, axiom_reports=reports, removed_residue_rejected=True,
                   base_sha256={p.name:sha(p) for p in here.parent.glob('*.lean')},
                   lean=subprocess.check_output([lean,'--version'],text=True).strip())
    (build/'lean-result.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print('Extension passed. The weakened residue table was rejected.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('base',type=Path,help='build directory from supplementary/replay.sh')
    replay(p.parse_args().base)
