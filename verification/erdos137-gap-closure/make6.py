from pathlib import Path
from hashlib import sha256
p=Path('../erdos137-k4-k5/erdos137_k4_famA.cpp')
s=p.read_text()
assert sha256(p.read_bytes()).hexdigest()=='27a2e73821610eb79fdd4a74c29bc0b263f4ecca951fee0a4143cc3feed2f4a3'
s='''// Adapted from the width-four Family A worker. See GAP_REPORT.md.
// k6 P b_lo b_hi residue stride [small-test power of 2]
// P is 3 or 6. Enumerate N=P*b*h^2, b|h and N+1 odd powerful.
'''+s[s.index('#include'):]
s=s.replace('Z B_cur;   // B = 2 * b_odd (B == 2 mod 4)','Z B_cur, P; // B_cur=P*b_cur').replace('Z b_odd;   // odd squarefree b','Z b_odd;').replace('b_odd','b_cur').replace('(< 2^125 < 2^128)','(< 2^126)')
s=s[:s.index('static inline U compute_N_bound')]+s[s.index('struct V'):]
s=s.replace('return narrow(dot(u, v) / scale);','assert(dot(u,v)%scale==0); return narrow(dot(u, v) / scale);')
s=s[:s.index('    // Require 2')] + '''    if(N%9==0 || N%3 || (N%4!=(P==3?0:2))) return;
    if(N%5!=2 && N%5!=3) return;
    if(N%(P*power(U(b_cur),3))) return;
''' +s[s.index('    ++count_hit;'):]
s=s.replace('H z = (c * power(u, d - j) * power(v, j)).x / den_cur;', '''H num = (c * power(u, d - j) * power(v, j)).x;
            assert(num%den_cur==0);
            H z=num/den_cur;''')
s=s[:s.index('                    if (b_cur == 1')] + '''                    longside<d,H>(L,w,m);
                }
            }
    }
}

// Exact upper bound from N*b^3.09 < 2^120 or 20*2^128.
// Use floor(16*2^(.09*i))/16 <= b^.09 on [2^i,2^(i+1)).
constexpr Z lowers[] = {''' + ','.join(str(next(j for j in range(100) if (j+1)**100>16**100*2**(9*i)))for i in range(23))+'''};
U height(Z b){
    U d=power(U(b),3)*lowers[63-__builtin_clzll(b)];
    if(P==3)return (U(1)<<124)/d;
    // floor(320*2^128 / d), with d >= 16*7^3.
    assert(b>=7 && d>320);
    U q=~U(0)/d, r=~U(0)%d;
    return 320*q+320*(r+1)/d;
}

int main(int argc,char** argv){
    assert(argc==6 || argc==7);
    P=atoll(argv[1]);
    Z bl=atoll(argv[2]),bh=atoll(argv[3]);
    jj=atoll(argv[4]); nj=atoll(argv[5]);
    assert((P==3||P==6)&&bl>=1&&bl<=bh&&bh<=(P==3?709330:2559690));
    assert(jj>=0&&jj<nj&&nj<=1024);
    Z test=argc==7?atoll(argv[6]):0;
    assert(test>=0&&test<=120);
    vector<unsigned char> skip(bh+1);
    for(Z i=2;i*i<=bh;i++)
        for(Z j=i*i;j<=bh;j+=i*i)skip[j]=1;
    for(Z a=1;3*a*a<=4*P*bh;a++)for(Z x=0;x<=a/2;x++){
        for(Z c=max(a,(P*bl+x*x+a-1)/a);;c++){
            B_cur=a*c-x*x;
            if(B_cur>P*bh)break;
            if(B_cur%P)continue;
            b_cur=B_cur/P;
            if(skip[b_cur]||gcd(b_cur,P)>1||gcd(gcd(a,2*x),c)>1)continue;
            // P*b is a nonsquare mod 5.
            if(B_cur%5!=2 && B_cur%5!=3)continue;
            U Nmax=height(b_cur);
            if(test)Nmax=min(Nmax,U(1)<<test);
            if(P*power(U(b_cur),3)>Nmax)continue;
            bound=Nmax+1;
            den_cur=power(H(a),6);
            Lattice t(a,{x,1},3),s(a,{x,-1},2);
            search<3>(t,s);
            search<2>(s,t);
        }
    }
    printf("passed %llu\\n",count_hit);
    return 0;
}
'''
Path('k6.cpp').write_text(s.replace('#include <numeric>','#include <numeric>\n#include <vector>'))
