"use strict";

/*
 * Run with Node.js. No dependencies, input files or network access are needed.
 *
 * Finite check of an obstruction to weighted interpolation for order 5102.
 * For every nonzero complex polynomial F of total degree at most four,
 *
 *    sum_P weight(P) * mult_P(F) <= 1000 * deg(F).
 *
 * In fact the same holds for products of factors of degree at most four.
 * Here P=(t,s) with 0<=s<=t<=7. The coordinates (s,t-s) of JetMoment5102
 * are related by an invertible linear map, so multiplicities are unchanged.
 * The weights below are freshL1. Their row sums give exactly the residual
 * masses for the test depths (720000,706000,720000,720000) in prime order.
 * These are abstract weights. The check does not assert that an integer
 * binomial counterexample realizes them or settle order 5102.
 *
 * Why a finite check suffices:
 * 1. Multiplicities and degrees add under products, so we need only consider
 *    irreducible factors over C. A constant contributes nothing. A line
 *    through two of our points is determined by that pair. Other lines
 *    have weight at most the largest individual weight.
 * 2. For an irreducible plane curve of degree d=2,3,4, Bezout gives a sum
 *    of multiplicities at most d on every line. We only use t, s, t-s
 *    constant. The plane genus bound gives
 *       sum_P m_P(m_P-1)/2 <= (d-1)(d-2)/2.
 *    This follows by projective closure, using that each singularity
 *    contributes at least m_P(m_P-1)/2 to the genus defect. In particular
 *    m_P<=d-1. Points of weight zero can be left unconstrained.
 * 3. Vanishing to order m_P is a homogeneous integer linear system on the
 *    coefficients of F, using all Hasse derivatives of orders below m_P.
 *    If a nonzero complex solution exists, all full-column minors vanish
 *    as integers. Therefore the system still has a nonzero solution over
 *    any prime field. There is no need to reduce complex coefficients.
 *    We test the necessary modular conditions, independently at two primes.
 * 4. The search is finite: at most 34 positive-weight points, at most four
 *    choices per point. It prunes with upper bounds proved below. Neither
 *    run depends on a size cutoff for n, j, or the number of prime factors.
 *
 * This is an independent numerical check, not a Lean proof. All arithmetic
 * is exact with JavaScript Number: d<=4, coordinates<=7, moduli<=1013.
 * A dot product has at most 15 terms each below 1013^2. The other integer
 * computations, including all scores, are also well below 2^53.
 */

const weights = [
  [280],
  [147, 147],
  [89, 102, 89],
  [246, 254, 254, 246],
  [184, 212, 208, 212, 184],
  [0, 62, 78, 78, 62, 0],
  [48, 133, 207, 224, 207, 133, 48],
  [6, 90, 164, 240, 240, 164, 90, 6]
];

function requireCheck(ok, message) {
  if (!ok) throw new Error(message);
}

const points = [];
for (let t = 0; t < 8; ++t) {
  const row = weights[t];
  requireCheck(row.length === t + 1, "Incorrect row length");
  requireCheck(row.every(w => Number.isInteger(w) && w >= 0 && w <= 1000),
               "Invalid weight");
  const mass = row.reduce((x, y) => x + y, 0);
  requireCheck(mass === [280, 294, 280, 1000, 1000, 280, 1000, 1000][t],
               "Incorrect residual mass");
  for (let s = 0; s <= t; ++s) {
    points.push({t, s, lines: [t, s, t-s], weight: row[s], index: points.length});
  }
}

function checkLines() {
  const seen = new Set();
  let maximum = 0;
  for (const a of points) {
    for (const b of points) {
      if (a.index >= b.index) continue;
      const onLine = points.filter(p =>
        (p.t-a.t)*(b.s-a.s) === (p.s-a.s)*(b.t-a.t));
      const key = onLine.map(p => p.index).join(",");
      if (seen.has(key)) continue;
      seen.add(key);
      const mass = onLine.reduce((sum, p) => sum + p.weight, 0);
      requireCheck(mass <= 1000, "Overweight line through " + key);
      maximum = Math.max(maximum, mass);
    }
  }
  requireCheck(seen.size === 294, "Wrong number of grid lines");
  console.log("Lines checked:", seen.size, "maximum weight:", maximum);
}

function inverseTable(q) {
  const inv = [0];
  for (let a = 1; a < q; ++a) {
    for (let b = 1; b < q; ++b) {
      if (a*b % q === 1) {
        inv[a] = b;
        break;
      }
    }
    requireCheck(inv[a] !== undefined, "Nonprime modulus");
  }
  return inv;
}

// Hasse derivative (a,b) of X^i Y^j at (t,s). Only a,b<=2 are needed.
function choose(n, k) {
  requireCheck(0 <= k && k <= 2, "Derivative outside supported range");
  return k === 0 ? 1 : k === 1 ? n : n*(n-1)/2;
}

function jet(point, degree, q) {
  const result = [];
  for (let k = 0; k < degree-1; ++k) {
    const order = [];
    for (let a = 0; a <= k; ++a) {
      const b = k-a;
      const row = [];
      for (let m = 0; m <= degree; ++m) {
        for (let i = 0; i <= m; ++i) {
          const j = m-i;
          const entry = i < a || j < b ? 0 :
            choose(i, a)*choose(j, b)*point.t**(i-a)*point.s**(j-b);
          row.push(entry % q);
        }
      }
      order.push(row);
    }
    result.push(order);
  }
  return result;
}

// For a remaining genus budget b and any lambda>=0, charge lambda*b up
// front. At a point of weight w, the k-th extra copy, counting from k=0,
// has remaining value w-lambda*k, since 0+...+(m-1)=binom(m,2).
// Ignoring negative values and the order in which copies must be selected
// can only increase the optimum. In one parallel family, each point belongs
// to a unique line. On each line we take at most its remaining capacity of
// largest nonnegative values. Each family and each lambda gives a valid
// upper bound independently. These constants only affect running time.
const prices = [0, 65, 110, 160, 205, 245, 280];

function suffixBounds(list, degree) {
  const table = [];
  for (let i = 0; i <= list.length; ++i) {
    const suffix = [];
    for (const lambda of prices) {
      const groups = Array.from({length: 24}, () => []);
      for (let j = i; j < list.length; ++j) {
        for (let family = 0; family < 3; ++family) {
          const group = groups[8*family + list[j].lines[family]];
          // Allow an extra copy when d=2 or 3. This only weakens the bound.
          for (let k = 0; k < Math.min(degree, 3); ++k)
            group.push(Math.max(list[j].weight-lambda*k, 0));
        }
      }
      suffix.push(groups.map(group => {
        group.sort((a, b) => b-a);
        const prefix = [0];
        for (let k = 0; k < degree; ++k)
          prefix.push(prefix[k] + (group[k] || 0));
        return prefix;
      }));
    }
    table.push(suffix);
  }
  return table;
}

function checkDegree(degree, q, reverseTies) {
  requireCheck(degree >= 2 && degree <= 4, "Degree outside supported range");
  const inv = inverseTable(q);
  const list = points.filter(p => p.weight > 0).sort((a, b) =>
    b.weight-a.weight || (reverseTies ? b.index-a.index : a.index-b.index));
  const n = list.length;
  const dimension = (degree+1)*(degree+2)/2;
  const target = 1000*degree;
  const jets = list.map(p => jet(p, degree, q));
  const upper = suffixBounds(list, degree);
  const capacities = Array(24).fill(degree);
  const matrix = Array(dimension).fill(null);
  const pivots = [];
  let nodes = 0, pencils = 0;

  // Only new pivot rows are written. Removing them in reverse order
  // restores the system at the parent node exactly.
  function insert(input) {
    const row = input.slice();
    for (let i = 0; i < dimension; ++i) {
      if (!row[i]) continue;
      if (!matrix[i]) {
        const factor = inv[row[i]];
        for (let j = i; j < dimension; ++j) row[j] = row[j]*factor % q;
        matrix[i] = row;
        pivots.push(i);
        return;
      }
      const factor = q-row[i];
      for (let j = i; j < dimension; ++j)
        row[j] = (row[j]+factor*matrix[i][j]) % q;
    }
  }

  function dot(row, vector) {
    let value = 0;
    for (let j = 0; j < dimension; ++j) value += row[j]*vector[j];
    return value % q;
  }

  function nullVector(free) {
    const vector = Array(dimension).fill(0);
    vector[free] = 1;
    for (let i = dimension-1; i >= 0; --i)
      if (matrix[i]) vector[i] = (q-dot(matrix[i], vector)) % q;
    return vector;
  }

  // In a two-dimensional kernel, a new constraint a*u+b*v=0 either
  // vanishes identically or picks one projective direction, identified
  // by a/b (or q when b=0). Once two conflicting directions are required
  // at a point, this and all higher multiplicities there are impossible.
  // We count every copy allowed by the chosen direction, ignoring both
  // the remaining genus budget and competition between different points
  // for the same line. This is again an upper bound, not a feasibility
  // test. For a one-dimensional kernel any nonzero constraint is fatal.
  function checkPencil(i, total) {
    ++pencils;
    const basis = [];
    for (let col = 0; col < dimension; ++col)
      if (!matrix[col]) basis.push(nullVector(col));
    requireCheck(basis.length === 1 || basis.length === 2, "Bad kernel size");
    const scores = new Map();
    let fixed = total, best = 0;
    for (let j = i; j < n; ++j) {
      const point = list[j];
      let direction = null;
      const cap = Math.min(degree-1,
        ...point.lines.map((r, family) => capacities[8*family+r]));
      for (let k = 0; k < cap; ++k) {
        let conflict = false;
        for (const row of jets[j][k]) {
          const a = dot(row, basis[0]);
          const b = basis.length === 2 ? dot(row, basis[1]) : 0;
          if (!a && !b) continue;
          const key = b ? a*inv[b] % q : q;
          if (basis.length === 1 || (direction !== null && direction !== key)) {
            conflict = true;
            break;
          }
          direction = key;
        }
        if (conflict) break;
        if (direction === null) {
          fixed += point.weight;
        } else {
          const score = (scores.get(direction) || 0) + point.weight;
          scores.set(direction, score);
          best = Math.max(best, score);
        }
      }
    }
    requireCheck(fixed+best <= target, "Unresolved pencil of degree " + degree);
  }

  function visit(i, budget, total) {
    ++nodes;
    if (pivots.length === dimension) return;
    requireCheck(total <= target, "Unresolved partial support of degree " + degree);
    if (i === n) return;
    for (let k = 0; k < prices.length; ++k) {
      const bounds = upper[i][k];
      for (let start = 0; start < 24; start += 8) {
        let bound = total + budget*prices[k];
        for (let r = start; r < start+8; ++r)
          bound += bounds[r][capacities[r]];
        if (bound <= target) return;
      }
    }
    if (pivots.length >= dimension-2) {
      checkPencil(i, total);
      return;
    }
    const point = list[i];
    const lines = point.lines.map((r, family) => 8*family+r);
    const cap = Math.min(degree-1, ...lines.map(r => capacities[r]));
    const rank = pivots.length;
    for (let m = 0; m <= cap; ++m) {
      const cost = m*(m-1)/2;
      if (cost > budget) break;
      if (m > 0) {
        for (const row of jets[i][m-1]) insert(row);
        if (pivots.length === dimension) break;
      }
      for (const r of lines) capacities[r] -= m;
      visit(i+1, budget-cost, total+m*point.weight);
      for (const r of lines) capacities[r] += m;
    }
    while (pivots.length > rank) matrix[pivots.pop()] = null;
  }

  visit(0, (degree-1)*(degree-2)/2, 0);
  console.log("Prime", q, "degree", degree, "nodes", nodes, "pencils", pencils);
}

checkLines();
for (const prime of [1009, 1013])
  for (const degree of [2, 3, 4]) checkDegree(degree, prime, prime === 1013);
console.log("Verified the weighted inequality for degrees at most four.");
