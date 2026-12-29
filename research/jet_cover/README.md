# From one interpolation test to a bound in every degree

A nonzero polynomial can vanish to high order at selected points. How much total order can we demand at a fixed degree? This question tests how far the auxiliary-polynomial argument for index eight can go.

We use the 36 points
$$
T=\{(x,y)\in\mathbf N^2:x+y\le7\}.
$$
A row here means the points with $x+y=t$ in this small triangle. It differs from the binomial row indexed by $n$ in the original problem.

## What Lean proves

For a field $K$, finitely many points $P_i\in K^2$ and integer weights $b_i\ge0$, prescribe the Taylor coefficients of all monomials of total degree below $b_i$ at each point. The resulting truncated Taylor polynomial is called a jet. Write $\mathfrak m_i$ for the ideal of polynomials vanishing at $P_i$.

**Finite test.** Suppose every choice of jets has a simultaneous interpolant of total degree strictly less than $D$, where $D>0$. Then **every** nonzero polynomial $F$ satisfies
$$
\sum_i b_i m_i\le D\deg F
\qquad\text{whenever } F\in \mathfrak m_i^{m_i}\text{ for all }i.
$$
This is [degree_bound](../../Erdos699/JetDegree.lean). The theorem does not assume irreducibility or characteristic zero.

**Example.** On $T$ over a characteristic-zero field, give every point weight one. For a point $(x,y)$ with $z=7-x-y$, use the product
$$
\prod_{j<x}(X-j)\ \prod_{j<y}(Y-j)\ \prod_{j<z}(7-X-Y-j).
$$
It is nonzero at the chosen point. At any other grid point, at least one of the three coordinates is smaller, so a factor vanishes. Normalizing the products gives all simple data in degree at most seven. The [Lean proof](../../Erdos699/JetSimple.lean) concludes $\sum_{P\in T}m_P\le8\deg F$ for arbitrary orders and degrees. The example $F=X+Y-7$ shows that 8 is optimal.

## Why the test works

1. **Amplify.** Put $J=\bigcap_i\mathfrak m_i^{b_i}$. A representative of degree below $D$ exists in every residue class modulo $J$. Reducing the products of representatives by the two variables gives generators of $J$ of degree at most $D$. [Induction on powers](../../Erdos699/JetAmplify.lean) gives representatives modulo $J^k$ in degree below $kD$. Since $J^k\subseteq\mathfrak m_i^{kb_i}$, one obtains simultaneous interpolation at the enlarged orders. The formal argument also constructs the required simultaneous residue classes.
2. **Compare dimensions.** Put $T(s)=s(s+1)/2$ and $d=\deg F$. Both the space of polynomials of degree below $s$ and the quotient by a point ideal to power $s$ have [dimension $T(s)$](../../Erdos699/JetPlane.lean). Multiplication by $F$ injects polynomials of degree below $kD-d$ vanishing to orders $kb_i-m_i$ into the kernel of the enlarged jet map. The [linear algebra inequality](../../Erdos699/JetCodimension.lean) yields, for sufficiently large $k$,
   $$
   \sum_i T(kb_i)+T(kD-d)\le T(kD)+\sum_i T(kb_i-m_i).
   $$
   Drop zero-weight points first.
3. **Use integrality.** Expand the triangular numbers. Any excess of the weighted sum above $Dd$ is at least one. Multiplying that excess by $k>\sum_i T(m_i)$ contradicts the inequality, once $kD\ge d$ and $kb_i\ge m_i$. The [integer argument](../../Erdos699/JetGrowth.lean) also tolerates a fixed extra degree and a fixed rank deficit when the corresponding inequalities hold at all scales.

**Removing lines.** A line whose incident orders sum to more than $d$ [divides $F$](../../Erdos699/JetLine.lean). Remove it, lower the incident orders by one down to zero, and repeat. Suppose $D=R+\sum_L a_L$, $b_i\le r_i+\sum_{L\ni P_i} a_L$ and $\sum_{P_i\in L} b_i\le D$ for every listed line. After removal, each remaining line inequality costs at most the remaining degree. Each removed factor costs at most $D$ in the original weighted sum. Consequently [peel_bound](../../Erdos699/JetPeel.lean) only needs the interpolation test for $r$ at cutoff $R$.

## Two applications at index eight

The profile below is a historical test of the interpolation method. A [separate arithmetic inequality](../../Erdos699/ProjectedPowers.lean) derived from the estimates for 1602 now excludes it for every placement. See the [two replacement profiles and their degree bounds](../IntermediateResults.md#6-revisiting-the-interpolation-tests-for-2015-5102-and-1025).

Fix the normalized depths $(0.72,0.71,0.72,0.72)$ in prime order $2,3,5,7$. The digits of a placement give the rows carrying these depths. On an occupied row put $\alpha_t=1-x_t$ for its assigned depth $x_t$, and put $\alpha_t=1$ elsewhere. An auxiliary polynomial would need $\sum_t\alpha_t m_t>d$ to win a strict degree comparison at this profile. Here $m_t$ is a lower bound for the order at **every** point of row $t$.

The [placement check](../../Erdos699/JetWeights.lean) evaluates the four digits in Lean. Group A contains both placements with the prime 3 in position zero.

| Group | Placements | $200(\alpha_0,\ldots,\alpha_7)$ | Lean bound for $\sum\alpha_t m_t$ |
|---|---|---|---|
| A | 2015, 1025 | $(58,56,56,200,200,56,200,200)$ | $\le 1.01276d$ |
| B | 5102 | $(56,58,56,200,200,56,200,200)$ | $\le 1.01124d$ |

These [unconditional bounds](../../Erdos699/JetApplications.lean) combine simple interpolation with the lines $X=j,Y=j$ for $0\le j\le3$, the four rows $t=3,4,6,7$, and $X=Y$. The upper bounds are exact rational numbers. The next section improves the two bounds slightly and proves optimality within the line model.

Two further conclusions are independent of any matrix computation.

* For the prescribed weights, the [dimension-count inequalities](../../Erdos699/JetDimension.lean) rule out a strict gain at every degree by the ordinary or symmetric dimension test, also after [subtracting factors within the stated weight budget](../../Erdos699/JetWeights.lean).
* Consider an irreducible factor of degree $d$ with point multiplicities $u_i$. The [plane genus formula](https://arxiv.org/pdf/2101.07187#page=8) gives $\sum u_i(u_i-1)\le(d-1)(d-2)$. A factor distinct from the twelve listed lines satisfies $\sum_{P_i\in L}u_i\le d$ for each. **Given these numerical conditions**, [Lean proves](../../Erdos699/JetCeiling.lean) that excess over $200d$ for the weights in [JetDimension](../../Erdos699/JetDimension.lean) requires $d\le85$ in A and $d\le66$ in B. The genus formula itself is an external geometric input. Lean also verifies feasible numerical vectors at 83 and 66 respectively. Such vectors need not come from curves.

## The best possible line bounds

The [optimality theorem](../../Erdos699/JetOptimum.lean) proves a limit of a **method**. It does not say that a polynomial attaining that ratio exists. Both inequalities below apply to all nonzero polynomials over any characteristic-zero field. The ratio one is attained by $X+Y-3$.

| Group | Smallest provable coefficient in the line model | Cost $D$ | Scale $k$ |
|---|---:|---:|---:|
| A | $68057/67200\approx1.012753$ | 3,266,736 | 16,128 |
| B | $679547/672000\approx1.011231$ | 207,261,835 | 1,024,800 |

**Model.** Fix $q_t=200\alpha_t$ and clear denominators. A line budget consists of a positive integer $k$, point weights $\beta_P$, weights $a_L$ on any finite set of affine lines, and an optional uniform weight $r$. All weights are nonnegative integers. Require

$$
kq_t\le\sum_{P\text{ on row }t}\beta_P,\qquad
\beta_P\le r+\sum_{L\ni P}a_L,\qquad 8r+\sum_L a_L\le D.
$$

Also require $\sum_{P\in H}\beta_P\le D$ for the twelve test lines $X=j,Y=j$ with $0\le j\le3$ and $X+Y=t$ for $t=3,4,6,7$. These constraints are necessary for any point-weight inequality valid for every polynomial, by taking the equation of each test line as the polynomial. The target coefficient is $D/(200k)$.

**Attainment.** The two explicit certificates set $r=0$ and use those twelve lines and $X=Y$. They satisfy the additional removal bound on the thirteenth line too, so [line removal](../../Erdos699/JetPure.lean) proves the corresponding bounds for arbitrary polynomials. The lower-bound model only imposes the twelve tests. We do not infer a polynomial inequality from a general feasible budget without checking its removal conditions.

**Lower bound.** The [dual certificate](../../Erdos699/JetDual.lean) uses row prices
$c=(3146,2123,1270,1680,1344,569,960,800)$ and [point prices $w_P$](../../Erdos699/JetDualLines.lean). Every affine line in characteristic zero has total point price at most 2,806. For two or more incident grid points the line is determined by a pair. For zero or one point the bound is immediate. This is why one finite check covers arbitrary line families.

The sum of all point prices is at most $8\cdot2806$, so $\sum_P w_P\beta_P\le2806D$. On the vertical and horizontal lines at coordinates $0,1,2,3$ put prices $960,569,310,118$ respectively in each direction, with sum $3914$. At each grid point its price plus the prices of the incident test lines is at least its row price. Hence

$$
k\sum_t q_t c_t\le \sum_P c_{x_P+y_P}\beta_P
\le (2806+3914)D=6720D.
$$

The two dot products are 1,361,140 and 1,359,094. The explicit budgets attain equality. Thus changing the number of lines, their slopes or their rational weights cannot bring either bound down to one in this model. No external optimization solver is trusted by Lean.

**A reusable test.** For any assigned row depths $x_t$ the same prices require $\sum_t c_t x_t\ge5172$ to reach coefficient one, since $\sum c_t=11892$. For example, the prices on rows $0,1,2,5$ sum to 7,108. If these are the only occupied rows and all depths are at most $0.72$, their contribution is at most $5117.76$. This consequence applies regardless of the assignment of the four depths to those rows. It measures the power of the line argument only.

The [small calculator](line_limit.py) evaluates this necessary bound using exact fractions, with no GPU or third-party package. A result at most one is inconclusive. The lower bound need not be attained for arbitrary inputs.

~~~bash
python3 -I -B research/jet_cover/line_limit.py 2015 0.72 0.71 0.72 0.72
~~~

At the example depths the bound exceeds one for 18 entries in the [68-placement table](../EightMethod.md). They all have occupied rows $0,1,2,5$. This is a count of tests at one input, independent of the question of whether the depths can arise in a binomial row.

## The sharp bound and its verification status

For the sharper target $\sum\alpha_t m_t\le d$, use the first twelve lines above, with weight two on $t=3,4$ and one on the other ten. This leaves $200-14=186$. The [two Lean implications](../../Erdos699/JetCases.lean) assume simultaneous interpolation for the residual weights in degree at most 185. The [grid geometry](../../Erdos699/JetGrid.lean), line budgets, residual weights, and implications to **all** degrees are checked in Lean.

The remaining finite hypotheses were checked by exact modular arithmetic **outside Lean**. The rank tests are absent from the Lean trust chain. They concern this fixed profile alone. They neither construct an exceptional binomial row nor exclude one of the three placements.

The matrix columns are $X^iY^j$ for $i+j<186$. At $(x,y)$ with residual weight $r$, include the rows $(a,b)$ with $a+b<r$. The entry is the coefficient of $U^aV^b$ in $(x+U)^i(y+V)^j$,
$$
\binom ia\binom jb x^{i-a}y^{j-b},
$$
with entry zero for $a>i$ or $b>j$. Translation identifies this map with reduction modulo the point ideal to power $r$. Its entries are integers. A full-rank minor modulo a prime is nonzero over every characteristic-zero field.

Swapping the coordinates permutes the input and output bases. In odd characteristic, split both into symmetric and alternating parts. Retain one representative of each swapped pair, keeping fixed indices only in the symmetric part. The symmetric basis uses twice the monomial on a fixed index, a harmless nonzero scaling.

| Profile | Symmetric rank / columns | Alternating rank / columns | Total rank / columns |
|---|---:|---:|---:|
| A | 8,726 / 8,742 | 8,648 / 8,649 | 17,374 / 17,391 |
| B | 8,679 / 8,742 | 8,603 / 8,649 | 17,282 / 17,391 |

Reproduce the direct calculation modulo 65,519 from the repository root with an NVIDIA GPU, CUDA 12 NVRTC and Python 3.10 or later. Set the environment variable NVRTC to the library's full path if it is outside the loader's search path.

~~~bash
python3 -I -B research/jet_cover/check_rank.py --negative-control
~~~

The [driver](check_rank.py) reads the residual arrays from Lean source. The [CUDA kernels](rank.cu) use integer arithmetic only. The prime is below $2^{16}$, so a product of two residues fits in 32 bits. Each block must have a strictly increasing pivot column for every row. The optional negative control deliberately duplicates a row of the first matrix and requires rejection. No search over binomial row numbers enters the check.

## Background and scope

The relation between interpolation and multiplicity bounds belongs to the theory of local positivity. See [Bauer et al., A primer on Seshadri constants](https://arxiv.org/abs/0810.0728) and [Bauer and Szemberg, Seshadri constants and the generation of jets](https://arxiv.org/abs/0902.2863). The [index-eight line argument](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/index_8_curve_obstruction) treats a different profile. Here the contribution is the elementary finite test in Lean, its combination with line removal, the two optimal line certificates and their common lower bound, and the explicit weight data for the higher-order tests. No priority claim is made.
