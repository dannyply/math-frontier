"""Run a real subrange with one visit omitted and test the prime masks separately."""
from pathlib import Path
import os
import subprocess
import sys
from direct_replay import check, inputs, here

target = Path(sys.argv[1]).resolve()
original = (here/'direct_replay.cpp').read_text()
check(original.count('++count;') == 1, 'unknown count loop')
damaged = original.replace('++count;', '''static bool skipped = false;
                if (!skipped) { skipped = true; continue; }
                ++count;''')
damaged = damaged.replace('int main() {','int missing_one() {')
# The first call constructs the prime list. Test the unmodified rejected()
# against all ten positions, by division on the integers themselves.
extra = r"""
bool slow(W n) {
    for (int d=1;d<=2;++d) for (int j=d;j<=9-d;++j) {
        bool blocked=false;
        for (int i=0;i<10 && !blocked;++i) {
            W t=d*n-j+i;
            for (const auto &q:small)
                if (t%q.p==0 && t%q.square!=0) { blocked=true; break; }
        }
        if (!blocked) return false;
    }
    return true;
}
int main() {
    bool caught=false;
    try { missing_one(); }
    catch (const runtime_error &e) {
        if (string(e.what())!="domain count mismatch") throw;
        caught=true;
    }
    require(caught);
    U seed=17;
    require(small.size()==299);
    int tested=0;
    for (int i=0;i<2000;++i) {
        seed=seed*6364136223846793005ULL+1;
        for (W n:{W(20+i), (W(seed)<<50)+seed%8191, (W(1)<<114)-1-i}) {
            require(rejected(n)==slow(n));
            ++tested;
        }
    }
    cout<<"One skipped visit detected. Placement masks agreed on "<<tested<<" inputs.\n";
}
"""
path = target/'direct_mutation.cpp'
path.write_text(damaged+extra)
exe = target/'direct_mutation'
subprocess.run([os.getenv('CXX','clang++'),'-std=c++17','-O3','-ftrapv','-fsanitize=undefined',
                '-fno-sanitize-recover=all',str(path),'-o',str(exe)],check=True)
rows = list(inputs())
check(rows[4*26].startswith('4 2 9930006 10538837'), 'test range')
res = subprocess.run([str(exe)],input='\n'.join(rows[4*26:5*26])+'\n',text=True,
                     stdout=subprocess.PIPE,check=True)
check(res.stdout=='One skipped visit detected. Placement masks agreed on 6000 inputs.\n',
      'mutation or mask check')
print(res.stdout,end='')
