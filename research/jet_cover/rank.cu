// Direct Hasse evaluation on the symmetric and alternating subspaces.
// All entries are canonical residues. With P < 2^16, a product fits uint32.
using U = unsigned int;
constexpr U P = 65519;
constexpr int D = 186;

extern "C" __global__ void evaluate(U *A, const U *binom, const U *jets,
                                   const U *mons, U m, U n, U odd) {
    U id = blockIdx.x * blockDim.x + threadIdx.x;
    if (id >= m*n) return;
    const U *r = jets + 2*(id/n);
    const U *c = mons + 2*(id%n);
    const U *x = binom + r[0]*D, *y = binom + r[1]*D;
    U a = x[c[0]] * y[c[1]] % P;
    U b = x[c[1]] * y[c[0]] % P;
    // For the diagonal monomial the symmetric basis vector is twice that monomial.
    A[id] = (a + (odd ? P-b : b)) % P;
}

// Each step searches the remaining columns in order, swapping rows only.
// The old pivot columns below the diagonal are never read again.
extern "C" __global__ void pivot(U *A, U *pivots, U m, U n, U k) {
    __shared__ U pos, start, col, row, inv;
    if (!threadIdx.x) {
        pos = m*n;
        start = k ? pivots[k-1]+1 : 0;
    }
    __syncthreads();
    for (U i=k+threadIdx.x; i<m; i+=blockDim.x) {
        for (U j=start; j<n; ++j) if (A[i*n+j]) {
            atomicMin(&pos, j*m+i);
            break;
        }
    }
    __syncthreads();
    if (pos == m*n) {
        if (!threadIdx.x) pivots[k] = n;
        return;
    }
    if (!threadIdx.x) {
        row = pos % m;
        pivots[k] = col = pos / m;
        U x = A[row*n+col], y = 1;
        for (U e=P-2; e; e>>=1) {
            if (e&1) y = y*x % P;
            x = x*x % P;
        }
        inv = y;
    }
    __syncthreads();
    for (U j=col+threadIdx.x; j<n; j+=blockDim.x) {
        U t = A[row*n+j];
        A[row*n+j] = A[k*n+j];
        A[k*n+j] = t*inv % P;
    }
}

extern "C" __global__ void eliminate(U *A, const U *pivots, U m, U n, U k) {
    U i=k+1+blockIdx.y, j=k+1+blockIdx.x*blockDim.x+threadIdx.x;
    U c=pivots[k];
    if (i >= m || j >= n || j <= c) return;
    U x=A[i*n+c];
    if (x) A[i*n+j] = (A[i*n+j] + P - x*A[k*n+j] % P) % P;
}
