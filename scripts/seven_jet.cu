// Each lane checks divisibility by one member of a coprime family.
// D is the degree, N=D+1, L the number of little-endian 32-bit limbs,
// M the largest Taylor order. 256 simultaneous moduli, each < 2^27.
// A dot product has <=321 terms, so its sum is below 2^63.
typedef unsigned int U;
typedef unsigned long long W;
typedef long long S;
#define lane threadIdx.x
#define idx(k) ((k)*256 + lane)
#define kernel extern "C" __global__ void

// Prepare the shift matrices from Pascal's rule and integer powers.
kernel pascal(U *tab, U *power, const U *mod) {
    U p = mod[lane];
    U x = blockIdx.x;
    if (x == SHIFTS) {
        for (int i=0; i<N; ++i) {
            tab[idx(i*M)] = 1;
            for (int j=1; j<M; ++j) {
                U c = 0;
                if (i>0) c = tab[idx((i-1)*M+j)] + tab[idx((i-1)*M+j-1)];
                tab[idx(i*M+j)] = c>=p ? c-p : c;
            }
        }
    } else {
        U base = x<OFFSET ? p+x-OFFSET : x-OFFSET;
        U z = 1;
        for (int j=0; j<N; ++j) {
            power[idx(x*N+j)] = z;
            z = ((W)z*base) % p;
        }
    }
}
kernel makeShift(U *out, const U *tab, const U *power, const U *mod) {
    int k = blockIdx.x, i = k/M%N, a = k%M, x = k/(N*M);
    if (i>=a) out[idx(k)] = (W)tab[idx(i*M+a)] * power[idx(x*N+i-a)] % mod[lane];
}
// Input A and B are two's-complement integers of L words each.
kernel residues(U *out, const U *data, const U *mod) {
    int k = blockIdx.x;
    int row = k/N%N, col = k%N;
    if (row+col>D) return;
    U p = mod[lane];
    const U *a = data+k*L;
    W z = (a[L-1]>>31) ? p-1 : 0;
    for (int j=L-1; j>=0; --j) z = ((z<<32) | a[j]) % p;
    out[idx(k)] = (U)z;
}
kernel shiftY(U *tmp, const U *coef, const U *mat, const U *mod, int y, int r) {
    int k = blockIdx.x, b = k%r, i = k/r%N, which = k/(r*N);
    W z = 0;
    for (int j=b; j<N-i; ++j)
        z += (W)coef[idx((which*N+i)*N+j)] * mat[idx((y*N+j)*M+b)];
    tmp[idx(k)] = z % mod[lane];
}
kernel checkX(U *bad, const U *tmp, const U *mat, const U *mod, int x, int r) {
    int k = blockIdx.x, b = k%r, a = k/r%r, which = k/(r*r);
    if (a+b>=r) return;
    W z = 0;
    for (int i=a; i<N-b; ++i)
        z += (W)tmp[idx((which*N+i)*r+b)] * mat[idx((x*N+i)*M+a)];
    if (z % mod[lane]) atomicOr(bad, 1u);
}
// Exact signed coefficient combination, carrying between limbs. The
// sum of the absolute weights is <2^29, so each accumulator fits in S.
kernel positive(U *bad, const U *data, const int *terms, int count, int size) {
    int k = blockIdx.x*blockDim.x+lane, x = k/size, y = k%size;
    if (x+y>=size) return;
    S carry = 0;
    U any = 0;
    for (int l=0; l<L; ++l) {
        for (int h=0; h<count; ++h) {
            const int *t=terms+4*h;
            int i=x-t[1], j=y-t[2];
            if (i<0 || j<0 || i+j>D) continue;
            U z = data[((t[0]*N+i)*N+j)*L+l];
            S limb = (l==L-1) ? (S)(int)z : (S)z;
            carry += limb*t[3];
        }
        any |= (U)carry;
        carry >>= 32;
    }
    if (carry<0 || (!carry && !any)) atomicOr(bad, 2u);
}
