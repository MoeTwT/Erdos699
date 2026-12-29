// Each thread tests one support. The origin removes the constant
// coefficient, leaving a 16 by 14 matrix. A full-rank reduction modulo
// 65521 proves full column rank over Q. All smaller ranks go to the
// exact integer check on the host, including accidental rank drops.
extern "C" __global__ void filterSupports(
    const unsigned *config, const unsigned *tables, unsigned char *out,
    unsigned start, unsigned count) {
  const unsigned id = blockIdx.x * blockDim.x + threadIdx.x;
  if (id >= count) return;
  unsigned index = start + id;
  unsigned axis[8] = {}, anti[8] = {};
  unsigned points[16];
  unsigned next = 0;
  axis[0] = anti[0] = 1;
  for (unsigned t = 1; t <= 7; ++t) {
    unsigned size = config[t];
    unsigned bits = config[config[8+t]+index%size];
    index /= size;
    for (unsigned s = 0; s <= t; ++s) {
      if (!(bits & (1u<<s))) continue;
      if (++axis[s] > 4 || ++anti[t-s] > 4) {
        out[id] = 0;
        return;
      }
      if (next == 16) { out[id] = 3; return; }
      points[next++] = 8*t+s;
    }
  }
  if (next != 16 || index != 0) { out[id] = 3; return; }
  unsigned mat[16][14];
  for (int i = 0; i < 16; ++i)
    for (int j = 0; j < 14; ++j)
      mat[i][j] = tables[14*points[i]+j];

  // Entries stay below P, and (P-1)^2 fits in an unsigned 32-bit word.
  // Reduce both products before subtracting, so the subtraction is exact.
  const unsigned P = 65521;
  for (int j = 0; j < 14; ++j) {
    int pivot = j;
    while (pivot < 16 && !mat[pivot][j]) ++pivot;
    if (pivot == 16) { out[id] = 2; return; }
    for (int k = j; k < 14; ++k) {
      unsigned a = mat[pivot][k];
      mat[pivot][k] = mat[j][k];
      mat[j][k] = a;
    }
    for (int i = j+1; i < 16; ++i) {
      unsigned x = mat[i][j];
      if (x == 0) continue;
      for (int k = j+1; k < 14; ++k) {
        unsigned b = mat[j][j]*mat[i][k] % P;
        unsigned c = x*mat[j][k] % P;
        mat[i][k] = (b+P-c) % P;
      }
    }
  }
  out[id] = 1;
}
