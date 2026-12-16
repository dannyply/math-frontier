// Compile one worker at a time and call its own height function without running its search.
#include <array>
#include <cstdint>
#include <cstdio>
#define main unused_worker
#if CASE == 0
#include "../erdos137-k3/erdos137_odd.cpp"
#elif CASE == 1
#include "../erdos137-k4-k5/erdos137_k4_famA.cpp"
#elif CASE == 2
#include "../erdos137-k4-k5/erdos137_k4_famB.cpp"
#elif CASE == 3
#include "../erdos137-k4-k5/erdos137_k4_famC.cpp"
#else
#error Unknown case
#endif
#undef main
using Words = std::array<uint64_t,3>;
Words cap(int b) {
    constexpr double exponent[] = {131.30,124.50,130.85,143.12};
    auto n = compute_N_bound(b,exponent[CASE]);
#if CASE == 1
    return {0,uint64_t(n >> 64),uint64_t(n)};
#else
    return {n.hi,n.mid,n.lo};
#endif
}
int main() {
    constexpr int limits[] = {3081255,1280045,2935005,9930005};
    for(int l=1;l<=limits[CASE];) {
        // An exact comparison at the minimum tests the whole bin.
        int u=std::min(l+l/2048,limits[CASE]);
        Words m=cap(l);
        for(int i=l+1;i<=u;i++)m=std::min(m,cap(i));
        printf("%d %d %016llx%016llx%016llx\n",l,u,
               (unsigned long long)m[0],(unsigned long long)m[1],(unsigned long long)m[2]);
        l=u+1;
    }
}
