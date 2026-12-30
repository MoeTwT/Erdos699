# Intermediate results that transfer to the remaining columns

The [original question](../Erdos699/Target.lean) is open. Write $G_i=\gcd(\binom ni,\binom nj)$. A failure at $i$ means $1\le i<j\le n/2$ and no prime at least $i$ divides $G_i$.

The [earlier guide](SolvedColumns.md) groups the methods by their role in a proof. Here the starting point is a specific intermediate statement, with the hypotheses needed to use it again.

| Old result | Additional deduction | Scope |
|---|---|---|
| [Normalized cubic discriminant](../Erdos699/CubicHessianFloor.lean) | [A joint test for an odd divisor of the row and a power of two in the column](../Erdos699/CubicMixedPart.lean) | 3 |
| [Small primes in the row](../Erdos699/RowPowers.lean) and [divisibility at a shifted position](../Erdos699/RowSlope.lean) | [Cubic bounds for rational approximations and two whole-row tests](../Erdos699/ShiftedSlope.lean) | 4, 5 |
| [Pair inequalities in earlier placement proofs](../Erdos699/ProjectedPowers.lean) and [the index factor](../Erdos699/PeakDivisor.lean) | [A stronger lower bound on the second index](../Erdos699/SixProjectedEdge.lean) | 6, large rows |
| [Twelve large primes](../Erdos699/EightTwelveFactors.lean) and [the last position](../Erdos699/EightLastPrimes.lean) | [Simultaneous divisibility across mixed products](../Erdos699/MixedFactors.lean) | 8 |
| [The three differences defining a cell](../Erdos699/EightAbsProfile.lean) and [the upper side of its frame](../Erdos699/WindowFloor.lean) | [342 possible cells](../Erdos699/ProjectedCells.lean) and [at most 3,857 exceptional rows](../Erdos699/EightSpanTotal.lean) | All failures with $i\ge7$ combined |
| [The cut used for 1602](../Erdos699/EightEarlySides1602Pairs.lean) and [the genus inequality](../Erdos699/JetDimension.lean) | [An excluded test point and six conditional degree bounds](../Erdos699/JetBoundary.lean) | 2015, 5102, 1025 |
| [Adjacent labels](../Erdos699/RowSlope.lean) and [position one in the original table](../Erdos699/OffsetOneEight.lean) | [A criterion on two adjacent integers](../Erdos699/OffsetTwoRows.lean) | All columns |

## 1. Keeping both parts of the cubic estimate

Set $C(j)=24192$ for odd $j$, $63504$ for $j\equiv2\bmod4$ and $24144$ for $4\mid j$. For every odd $u\mid n$ and every $2^t\mid j$, a failure at three implies

$$
C(j)(2^tu)^4<27n.
$$

To see why the factors multiply, keep the intermediate factor $H=\gcd(n,j)d$ from `i3_hessian_floor`. The old proof gives $n=H2^a$ and $16eH^4<27n$. Thus $u\mid H$. The [reduced column](../Erdos699/CubicForm.lean) $j/\gcd(n,j)$ is odd, so $2^t\mid\gcd(n,j)$. Coprimality now gives $2^tu\mid H$.

The lower bound $e\ge1509$ always applies. If $j$ is odd then $\gcd(n,j)$ is odd, hence $8\mid e$ and $e\ge1512$. If $j\equiv2\bmod4$ then $\gcd(n,j)\equiv2\bmod4$, hence $e\ge3969$. These are the three coefficients in [`i3_mixed_part`](../Erdos699/CubicMixedPart.lean).

Writing $n=2^su$ with $u$ odd gives a test using just $s,u,j,t$. A failure requires $C(j)2^{4t}u^3<27\cdot2^s$. This complements the [sixth-power bound in $2^t$](../Erdos699/CubicOrderBoundary.lean). The latter can be stronger when $t$ is large relative to $u$. The separate [frontier theorem](../Erdos699/CubicFrontier.lean) gives $2^{54}\mid n$ and $n>10^{20}$.

## 2. Why a degree drops at four and five

Let $B_4=1$ and $B_5=5$. For a failure in either column, the row restrictions guarantee an offset $u\in\{1,2\}$ at which neither 3 nor 4 divides $n-u$. For $a,q$ coprime with $2a\le q$ and either $3\mid q$ or $4\mid q$, the [shifted support lemma](../Erdos699/RowSlope.lean) gives a product of just $u+1$ factors. More precisely,

$$
n-u\mid B_i\prod_{r=0}^{u}|q(j-r)-a(n-u)|.
$$

The extra factor 2 from the support estimate can be cancelled. If the row term is even it is twice an odd number, and one of the consecutive labels already contributes a factor 2. None of the displayed factors vanishes, since this would give $q\mid n-u$. Bounding the product of the two outer terms together gives

$$
n-2\le B_i\max\{q,|qj-an|+q-2a\}^3.
$$

At $a/q=1/3$ the [central band at one third](../Erdos699/Third.lean) gives $|3j-n|\ge3$. Thus [`third_distance`](../Erdos699/ShiftedSlope.lean) gives $n-2\le B_i(|3j-n|+1)^3$. Compare the [older fourth power](../Erdos699/ThirdTransfer.lean) $n-3\le(|3j-n|+6)^4$ at four.

Two applications in the same file cover entire families of rows. Suppose $n=cp^e+t$ with $p$ prime, $p\ge i$, $p^e>i$ and $0\le t<i$. Each of the following conditions suffices for the original prime assertion for every admissible $j$ in that column.

* $t=0$ or $t\ge3$, and $B_i(c\max(t,2))^3<n-2$.
* $t\ne1$, $\gcd(n-1,6)=1$ and $B_i(c\max(t,1))^2<n-1$.

Here $c$ can grow. The [middle](../Erdos699/Middle.lean) and [third](../Erdos699/Third.lean) theorems exclude zero factors when comparing the two shifted ratios.

In particular, write $P=p^e>i$ for a power of a prime $p\ge i$ dividing $n-t$. Eliminating $c$ gives two [tests stated entirely in terms of a divisor](../Erdos699/ShiftedDivisor.lean). Each suffices for every admissible $j$.

* If $3\le t<i$, it suffices that $P^3\ge B_i t^3(n-t)^2$.
* If $2\le t<i$ and $\gcd(n-1,6)=1$, it suffices that $P^2\ge B_i t^2(n-t)$.

Equality is allowed. For example, in the first test $B_i(ct)^3\le n-t<n-2$.

## 3. What can be taken out of a placement proof

Many estimates used in a case proof require only $n\ge2^{100000000}$ and a window of fourteen consecutive terms. For example, see [the estimates used for 1620](../Erdos699/EightEarlySides1620Pairs.lean) and [the estimates for a fixed fourth position](../Erdos699/EightEarlyOnlyFourPairs.lean). [ProjectedPowers](../Erdos699/ProjectedPowers.lean) combines 143 pair inequalities. The case-specific lower bounds on the levels do not enter this list.

Let $P_p(n,w)$ be the largest power of $p$ dividing some $n-r$ with $0\le r<w$. The unconditional bound for $W=P_2(n,6)P_3(n,6)P_5(n,6)$ is

$$
W^{1000000}\le n^{2230520}.
$$

This improves the exponent $5522/2400$ of [the shorter-window bound](../Erdos699/WindowCaps.lean) in the common range. The older result starts at the much lower threshold $2^{524288}$ and is still needed there.

If a pair at six fails, [`dvd_mass`](../Erdos699/PeakDivisor.lean) gives $6G_6\mid W$. The [binomial ratio inequality](../Erdos699/LeeBasic.lean) gives $n^6\le G_6j^6$. Raising to the millionth power, cancelling the power of $n$ and removing a common exponent of 40 gives [`six_edge`](../Erdos699/SixProjectedEdge.lean)

$$
6^{25000}n^{94237}\le j^{150000}.
$$

Keeping the [centered comparison](../Erdos699/CenteredRatio.lean) instead gives
$6^{25000}(2n-5)^{150000}\le n^{55763}(2j-5)^{150000}$.
Since $(2n-5)(4j-5)-4n(2j-5)=10(n-2j)+25>0$, the sharper [shifted edge](../Erdos699/SixProjectedEdge.lean) is

$$
4^{150000}6^{25000}n^{94237}<(4j-5)^{150000}.
$$

For a failure at eight use the four lower levels $x_2,x_3,x_5,x_7$ at scale $10^6$ and width nine. The following are simultaneous upper bounds on the indicated sums.

| Primes | Previous bound used in the count | Bound now used |
|---|---:|---:|
| 2, 3 | 1,632,611 | 1,561,714 |
| 2, 5 | 1,581,666 | 1,545,400 |
| 2, 7 | 1,664,957 | 1,601,243 |
| 3, 5 | 1,535,833 | 1,490,125 |
| 3, 7 | 1,878,019 | 1,874,166 |
| 5, 7 | 1,598,909 | 1,524,433 |
| 2, 3, 5 | 2,300,833 | 2,230,517 |
| 2, 3, 7 | 2,387,999 | 2,387,999 |
| 2, 5, 7 | 2,318,000 | 2,211,833 |
| 3, 5, 7 | 2,372,000 | 2,263,991 |

For $2,3,7$ the unconditional 2,411,613 remains weaker than the [earlier failure-specific estimate](../Erdos699/LayerCaps.lean). Subtracting the four triple bounds from the [total lower bound](../Erdos699/EightGrowth.lean) of 2,470,584 gives the coordinate lower bounds $(206593,258751,82585,240067)$.

## 4. A prime can disappear from just one split

Write $M_{a,b}=\binom ja\binom{n-j}b$. The [mixed-product identities](../Erdos699/MixedFactors.lean) hold without a failure hypothesis. With $V_r=\binom nr/G_r$ and $a\le j$, $b\le n-j$, they give

$$
V_{a+b}\mid M_{a,b},\qquad
V_{a+b+1}\mid M_{a,b}\gcd(n-a-b,j-a).
$$

The second formula requires $a<j$ and $b<n-j$. It follows by applying the first formula at $(a+1,b)$ and $(a,b+1)$ and taking the gcd. This retains the exact possible loss.

For a failure at eight the same [twelve large primes](../Erdos699/EightTwelveFactors.lean) divide all nine products of degree eight. Here and below, large means at least 11. For $a+b=7$, the first seven positions still supply at least ten distinct large primes by [the subset estimate](../Erdos699/EightStrippedSubsets.lean).

If $p^e\mid n-7$ with $p$ large and $e\ge1$, then $j\bmod p\le7$. At the split $a=j\bmod p$, even $p$ is absent from $M_{a,7-a}$. At each of the other seven splits the entire $p^e$ divides the product. The [unoccupied last position](../Erdos699/EightLastPrimes.lean) yields two primes with different omitted splits. Thus at least six products of degree seven have twelve or more distinct large prime factors in common with $\binom n8$, and the remaining two have at least eleven. A single degree-seven product with ten or fewer therefore rules out a failure.

## 5. Removing a layer and bounding the remaining cells

Write $S=x_2+x_3+x_5+x_7$ and $T=2470584$. The [old frame](../Erdos699/EightAbsProfile.lean) bounds the first center coordinate $v$ by

$$
S+v\le2(x_2+x_5)+1285454+120584.
$$

The cap from section 3 gives $v\le2026254$. The highest shifted value $8\cdot241168+120584=2049928$ is impossible. This removes exactly twelve of the [354 surviving cells](../Erdos699/EightProfileBoxRows.lean). The [342-cell theorem](../Erdos699/ProjectedCells.lean) counts cells in a space of exponent ranges. They are different from the 68 residue classes of row numbers.

The second use of the frame is independent of the first. Subtract the same integer $d=\lfloor(S-T)/4\rfloor$ from all four coordinates. Each complementary triple has sum at most $T$, so every coordinate is at least $d$. The [translated vector](../Erdos699/CenteredLevels.lean) $z$ has three useful properties.

* Its three differences of pair sums agree exactly with those of $x$, hence it belongs to the same cell.
* Its total is between $T$ and $T+3$. All pair and triple upper bounds still hold.
* If $R_p$ is a reconstructed coordinate, the upper frame inequality gives $4z_p\le R_p+3$.

Consequently the largest level that can donate interpolation orders is at most
$M=\min(10^6,\lfloor(\max_pR_p+3)/4\rfloor)$.
This bound is for $z$. Applying it directly to $x$ would discard the surplus $S-T$ without justification.

Use the [common lower bound](../Erdos699/WindowFloor.lean) $L$ computed with the new pair and triple bounds. For a second row in the same cell, the overlap with $z$ is at least 2,350,000. In the [integer allocation theorem](../Erdos699/ExactOrders.lean), the added gain per order becomes $\lfloor120584L/M\rfloor$. The loss from rounding remains at most $3L$. The selected orders work on the original vector because $z_p\le x_p$ at every prime. [ReducedSpan](../Erdos699/ReducedSpan.lean) uses this allocation in the existing height comparison.

| Counting argument | Cells | Upper bound on distinct exceptional rows |
|---|---:|---:|
| [Previous order budget](../Erdos699/EightExactCount.lean) | 354 | 4,425 |
| [New projections and translated levels](../Erdos699/ProjectedCount.lean) | 342 | 4,211 |
| [Additional common depth](../Erdos699/EightSpanCount.lean) | 342 | 4,102 |
| [Separate Taylor orders](../Erdos699/EightSpanTotal.lean) | 342 | **3,857** |

As a numerical cross-check, removing the twelve cells from the old sum leaves 4,296. Updating the lower bounds gives 4,290, and using the translated ceilings gives 4,211.

The finite addition in `total_cost` sums proved bounds on the sizes of the cells. In `count_ge_seven` the input is an arbitrary finite set of distinct rows, each with any failing pair $7\le i<j\le n/2$. A collection of more than 3,857 distinct exceptional rows would contain a finite subset of size 3,858. No bound on the row numbers was used. The argument neither identifies the largest possible row nor deletes a new residue class.

## 6. Revisiting the interpolation tests for 2015, 5102 and 1025

A [cut used for 1602](../Erdos699/EightEarlySides1602Pairs.lean) says that the upper level at 3 is at most 706,579 or the one at 5 is at most 713,858. Shortening the window can only decrease each upper level. Passing to the lower levels subtracts one. This argument applies to each of the 143 cuts at every width up to 14. For a failure at eight, [`cut35_of_failure`](../Erdos699/ProjectedPowers.lean) gives

$$
x_3\le706578\quad\text{or}\quad x_5\le713857.
$$

The [original interpolation profile](jet_cover/README.md) $(720000,710000,720000,720000)$ violates this disjunction. It satisfies the weaker sum bound $x_3+x_5\le1490125$. Keeping the two alternatives is essential.

[Section 9](#9-first-moments-on-parallel-lines) explains why both replacement profiles below are now excluded. Keep the prime order $2,3,5,7$. The following are the [degree ceilings on a selected factor](../Erdos699/JetBoundary.lean) at two replacement profiles. The proof uses a different set of point weights for each entry, except for 2015 and 1025 in the first row, which share a set.

| Lower levels | 2015 | 5102 | 1025 |
|---|---:|---:|---:|
| $(720000,706578,720000,720000)$ | 120 | 79 | 120 |
| $(720000,710000,713857,720000)$ | 145 | 125 | 128 |

### What five lines already rule out

Write $q_t=10^6-x_t$, where the placement assigns the depths $x_t$ to rows of the 36-point grid. Empty rows have depth zero. Suppose the multiplicities $m_P$ are at least $r_t$ at every point of grid row $t$. If the sum of $m_P$ on each [test line](../Erdos699/JetGrid.lean) is at most the degree $d$, then the vertical axis gives $\sum r_t\le d$. The four diagonals at $t=3,4,6,7$ give $(t+1)r_t\le d$. The other rows have $q_t\le300000$ for all six tests. Hence

$$
\sum_t q_t r_t\le\left(300000+700000\left(\frac14+\frac15+\frac17+\frac18\right)\right)d=802500d.
$$

The [five-line estimate](../Erdos699/JetRowLines.lean) rules out strict row excess at **every degree** under these line hypotheses. The constant is sharp for the common numerical envelope with $q_t=300000$ at all four occupied rows. The witness at degree 280 does not assert that any curve exists.

### Why the degree ceilings concern a factor

A product can contain a test line as a factor, so the line estimates need not hold on the product. Row minima also need not add. For example, on the two points $(0,1),(1,0)$ the factors $X$ and $Y$ each have minimum order zero, whereas $XY$ has minimum order one.

Take a finite family of factors with degrees $d_a$ summing to at most $d$ and point orders $m_{a,P}$ whose sums dominate the row requirements $r_t$. Suppose the product has strict row excess $\sum_t q_t r_t>10^6d$. Choose weights $b_P$ at scale $S$ with $10^6\sum_{P\text{ in row }t}b_P\ge S q_t$. By [additivity of the weighted sums](../Erdos699/JetFactors.lean), some factor has

$$
\sum_P b_P m_{a,P}\ge Sd_a+1.
$$

For each factor, the numerical theorem assumes either that its point weight is at most $Sd_a$, or that it has degree at least three and satisfies the genus and twelve line bounds
$$
\sum_Pm_{a,P}(m_{a,P}-1)\le(d_a-1)(d_a-2),\qquad
\sum_{P\in L}m_{a,P}\le d_a.
$$
The selected factor must satisfy the second alternative. Its degree is between 3 and the table entry. Its individual row minima need not satisfy the original strict inequality.

With $W=\sum b_P$ and $Q=\sum b_P^2$, the [general genus estimate](../Erdos699/JetDimension.lean) for $N$ points gives

$$
\max(0,2Sd_a+2-W)^2\le Q\bigl(4(d_a-1)(d_a-2)+N\bigr).
$$

The extra 2 comes from integrality. Expanding about a threshold rules out the entire tail of degrees. The [integer quadratic estimate with line bounds](../Erdos699/JetCeiling.lean) then removes shorter intervals. For 5102 on the first profile, the tail starts at 108. Three certificates exclude 80–84, 85–94 and 95–107.

The degree-66 multiplicities from [an earlier example](../Erdos699/JetCeiling.lean) meet the genus and line bounds and have strict point excess for all five new weight systems. This is checked in [`simultaneous_66`](../Erdos699/JetBoundary.lean). Thus those numerical conditions alone cannot give an upper bound below 66. The witness does not produce a curve or a binomial counterexample.

As an additional finite diagnostic, the degree-66 vector also passes the line and conic intersection tests beyond the twelve specified lines. The maximum on the 294 lines containing two or more grid points is 66, attained twelve times. Among 154,723 irreducible conics containing at least five grid points, the unique maximum is 126, below $2\cdot66$. It occurs on $x^2+y^2-5x-5y+10=0$. This enumeration is outside Lean.

The [independent diagnostic](verify_025_dimension.py) checks both replacement profiles against the pair cuts and the earlier tables. It also checks the five weight vectors against the dimension, line and conic estimates. The Lean theorems use explicit hypotheses for the factor data. They do not rely on the diagnostic.

## 7. Two adjacent integers can settle a whole row

Let $P=p^e$ for a prime $p\ge7$. Suppose

$$
P\mid n-2,\qquad P^2\ge2(n-2),\qquad \gcd(n-1,210)=1.
$$

Then the original assertion holds for **every** $1\le i<j\le n/2$ on that row. The [whole-row theorem](../Erdos699/OffsetTwoRows.lean) does not impose an upper bound on $n$. For instance, take $n=210cP+2$ with $1\le c$ and $420c\le P$. The cofactor can grow with $P$. Already $P=7^e$ and $c=1$ work for every $e\ge4$. These rows are all divisible by four, so the [criterion requiring the absence of four small squares](../Erdos699/Reduction.lean) cannot certify them.

The three ranges of $i$ use different parts of earlier work.

* The [small-column theorem](../Erdos699/Small.lean) gives the result at one and two.
* For $3\le i\le6$, write $n=cP+2$, so $P\ge2c$. A failure would force $j=aP+s$ with $0<a<c$ and $s\in\{0,1,2\}$ by the binomial digit test. At offset one, [the support lemma](../Erdos699/RowSlope.lean) forces $n-1$ to divide $|cs-a|\,|c(s-1)-a|$. Both factors are positive. In some order they are at most $c$ and $2c$. This gives $cP+1\le 2c^2$, a contradiction. More generally the [two-label argument](../Erdos699/OffsetTwo.lean) allows a factor $B$ in the divisibility bound when $P\ge2Bc$.
* For $i\ge7$, every one of the original 79 placements uses position one. By the [uniform placement theorem](../Erdos699/OffsetOneEight.lean), for each $3\le k\le1500000$ a failure would imply that at least one of $2^k,3^k,5^k,7^k$ divides $n-1$. This contradicts coprimality.

The middle range only needs $\gcd(n-1,30)=1$. Thus the [more general version](../Erdos699/OffsetTwoRows.lean) allows divisibility by seven provided $7^k\nmid n-1$ for some $3\le k\le1500000$. When $p=7$ and the row has admissible indices, $7\mid n-2$ already rules out $7\mid n-1$.

For a concrete comparison of the hypotheses, $107360=174\cdot617+2$ and $107359=7^3\cdot313$. Here $617$ is prime, $2\cdot174<617$ and $\gcd(107359,30)=1$. The test with $k=4$ applies even though the one with $k=3$ and the test with 210 both fail. The example illustrates the difference between the tests. The theorem applies without a numerical cutoff.

## 8. Counting residue points

Assume a failure at index eight. For every prime $p>7$ dividing $\binom n8$, put
$t=n\bmod p$ and $s=j\bmod p$. The digit test gives $0\le s\le t<8$.
We count $(t,s)$ **once**, even if several primes give the same pair.
In Lean, [`marks n j t`](../Erdos699/EightGridMarks.lean) is the set of second
coordinates in row $t$, and $B=$ `markCount n j` is the sum of its eight cardinalities.
Here a grid row $t$ represents the offset $n-t$ in one fixed binomial row $n$.

| Necessary condition | All 68 placements | 5102, 2015, 1025 |
|---|---:|---:|
| Distinct residue points $B$ | [15](../Erdos699/EightMixedMarks.lean) | [22](../Erdos699/EightWideConclusion.lean) |
| Different primes above 7 dividing $\binom n8$ | 15 | 22 |
| Different primes above 7 dividing both $\binom j8$ and $\binom{n-j}8$ | 15 | 22 |
| Distinct primes dividing $\binom n8/\gcd(\binom n8,210^K)$ for $0\le K\le1963023$ | 19 | 26 |

The [last count](../Erdos699/EightTotalFactors.lean) is exactly four more than the
number of large prime divisors of $\binom n8$. Each of $2,3,5,7$ survives throughout
this range. The bounds and their [contrapositives](../Erdos699/EightMarkTests.lean)
therefore also apply to a test for failure at any $i\ge7$, since only $i=8$ can fail there.

In the three specified placements, the [bound of 26](../Erdos699/EightWidePrime.lean)
holds for every $K\le92{,}899{,}998$. The proof of the improved point
count combines [Section 15](#15-excluding-a-quartic-at-a-single-candidate),
[Section 16](#16-excluding-nineteen-strong-marks),
[Section 17](#17-excluding-twenty-strong-marks) and
[Section 19](#19-excluding-twenty-one-strong-marks).

### Why a point can stand for several primes

Write $g_{ts}=\gcd(n-t,j-s)$. If $p^e$ is the full power of a large prime in
$n-t$, the digit test at $p^e$ gives $j\bmod p^e\le t<p$. Hence $j\bmod p^e=s$,
so $p^e\mid g_{ts}$. For an offset outside the four occupied positions, the
small-prime part divides 420. Consequently the [row divisibility lemma](../Erdos699/Eight025ConicRows.lean)
gives $n-t\mid420Z$ whenever $Z$ is divisible by the gcd at every marked point
of that row. This argument uses the full powers, with no size cutoff on $n$ or $j$.

Call such an unoccupied row *free*. There are four free rows, with
[only five possible sets of offsets](../Erdos699/EightFreeSets.lean).
Each has at least two marks. Two different free rows cannot both be
[covered by two labels](../Erdos699/Eight025Paid.lean), even allowing a
positive multiplier up to $2^{950}$ in place of 420. The
[conic argument](../Erdos699/EightConicAllRows.lean) interpolates the four
specified points and one further point. Divisibility forces the conic to
vanish at $(n,j)$ and then at other grid points with sufficiently large gcd.
The [finite cases](../Erdos699/EightConicSieve.lean) concern grid labels only.
They force a line factor incompatible with the separation estimates.
With at least one mark on each occupied row, the total is at least
$4+2+3+3+3=15$.

### The first two extra points in the three placements

The free rows are now $3,4,6,7$. Suppose they contain at most twelve marks in total.

1. If any free row is covered by two labels, the other three each need at least
   three marks. At least two have exactly three. They give two complete triples
   and the third provides three large gcds. The [cubic exclusion](../Erdos699/Eight025CubicAbsurd.lean)
   treats all twelve choices of the two complete rows and the order of the
   remaining two. The [line detected on the cubic](../Erdos699/Eight025CubicSplit.lean)
   can be divided out. At a simple root, the resulting small nonzero value
   cannot be divisible by the required large gcd.
2. Otherwise [all four rows are complete triples](../Erdos699/Eight025QuarticCount.lean).
   For each row $t$ let $S_t$ be the sum of its three labels. Two
   [interpolating quartics](../Erdos699/Eight025Quartic.lean) $F,G$ vanish at their
   twelve points and the origin. The four row divisibilities, the
   [extra divisor at the origin](../Erdos699/Eight025QuarticForce.lean) and the
   [height bound](../Erdos699/Eight025QuarticBound.lean) force both values at
   $(n,j)$ to be zero. The polynomial
   $$Q=\frac{G-(Y+S_3)F}{X-3}$$
   [has integer coefficients](../Erdos699/Eight025QuarticDivide.lean).
   Its values at the three marked points on row 3 are zero. Taking their
   alternating sum gives [a product](../Erdos699/Eight025QuarticTrace.lean)
   of 1008, a nonzero Vandermonde determinant and three factors
   $T_{346}T_{347}T_{367}$, where
   $$T_{tuv}=(u-t)S_v-(u-v)S_t-(v-t)S_u.$$
   Thus three points $(t,S_t)$ are collinear. The
   [three-row cubic argument](../Erdos699/Eight025CubicTrace.lean) excludes this.

This proves [at least thirteen marks on the four free rows](../Erdos699/Eight025Seventeen.lean)
and at least seventeen overall. More primes on the occupied rows cannot
compensate for fewer than thirteen marks on the free rows. Section 15 raises
these two bounds to fourteen and nineteen, respectively.

### A bound for every mixed product

For $a+b=k\le8$ let $M_{a,b}=\binom ja\binom{n-j}b$ and let $N_{a,b}$ count
the large primes dividing both $M_{a,b}$ and $\binom n8$. If a prime at
$(t,s)$ misses $M_{a,b}$, the digit test gives $s\ge a$ and $t-s\ge b$.
There are at most $\max(0,t+1-k)$ such points on row $t$. Summing proves
the [loss bound](../Erdos699/EightMixedMarks.lean)

$$
N_{a,b}\ge B-\frac{(8-k)(9-k)}2.
$$

In particular, when $k=7$, only $(7,a)$ can be lost. Many prime divisors could
share that point, which is why the bound uses distinct points. At $k=8$ every
large prime of $\binom n8$ divides every split.

### Size constraints

Let $D=\gcd(\binom n8,\binom nj)$. For $p=2,3,5,7$ let $t_p$ be the corresponding
occupied offset and set $H=\prod_p p^{\max_{s\le t_p}v_p(g_{t_p s})}$.
The [joint estimate](../Erdos699/Eight025ColumnLimits.lean) and the
[bound on the common divisor](../Erdos699/Eight025Ranges.lean) imply
$j^{10^6}>n^A$, $H^{10^6}<n^C$ and $(56D)^{10^6}>n^E$.

| Placement | $A$ | $C$ | $E$ |
|---|---:|---:|---:|
| 5102 | 957001 | 113361 | 2764900 |
| 2015 | 955035 | 118544 | 2758500 |
| 1025 | 942629 | 151249 | 2726000 |

For these three placements [the origin](../Erdos699/EightConicCount.lean) satisfies
$g_{00}^{10^6}\ge n^{166099}$. For [all 68 placements](../Erdos699/EightGridSeven.lean)
at least seven of the eight offsets have some $s\le t$ with
$g_{ts}^{10^6}>n^{11239}$. These tests leave open the existence of a row meeting them.

## 9. First moments on parallel lines

The [updated Padé comparison](../Erdos699/EightPeakBoundary.lean) implies
$\min(x_3,706896)+\min(x_5,714196)<1420627$ for every failing row.
The two replacement profiles in Section 6 give 1420774 and 1420753, so both
are excluded. The bound improves to 1420610 for $n\ge2^{500000000}$.

A separate obstruction concerns **which multiplicities can come from one
polynomial**. Suppose $F$ has total degree $d$ and does not vanish identically
on a line $X=c$. If the required point orders on that line sum to $d$, then
$$
 F(c,Y)=A\prod_s(Y-s)^{m_{cs}}.
$$
The coefficient of $Y^d$ is independent of $c$ and the coefficient of
$Y^{d-1}$ is affine in $c$. Thus the first moments $\sum_s s m_{cs}$ must
be affine on the saturated lines. The [Lean proof](../Erdos699/JetParallel.lean)
works in characteristic zero. For the degree-66 candidate in Section 6 the
four moments are 123, 177, 172 and 135. The first three violate this identity.
The leading coefficient must vanish, forcing all four vertical lines to
divide $F$. This excludes that multiplicity pattern for an irreducible factor.

For the two new profiles below, the columns give bounds on the degree of
a factor with strict point excess, under the [genus and line hypotheses](#why-the-degree-ceilings-concern-a-factor)
and [moment compatibility](../Erdos699/JetMoment.lean). The latter is proved
for irreducible polynomials of degree at least two in characteristic zero.
No existence of a factor or an exceptional integer row is assumed by the numerical tests.

| Lower levels in prime order $2,3,5,7$ | [5102](../Erdos699/JetMoment5102.lean) | [2015](../Erdos699/JetMomentPair.lean) | [1025](../Erdos699/JetMomentPair.lean) |
|---|---:|---:|---:|
| $(720000,706000,720000,720000)$ | 80 | 129 | 129 |
| $(720000,709300,713600,720000)$ | 175 | 220 | 158 |

When a direction has three saturated lines, their moments give a linear equation.
Otherwise each direction has at least two unsaturated lines among its first four.
This saves at least four units in the eight line inequalities. For the
[historical profile](../Erdos699/JetMomentOriginal.lean), the bounds drop from
66 to 61 in 5102 and from 85 to 79 in the other two placements.

### Independent checks for 5102

These diagnostics do not enter the Lean proof. Run them from the repository root.

* [`python3 research/verify_025_peak_ranges.py`](verify_025_peak_ranges.py)
  checks both profiles against the earlier tests and the 59 additional
  [truncated inequalities](../Erdos699/EightPeakTable.lean). Passing the listed
  necessary conditions does not establish that the profiles are attainable.
* [`node research/verify_025_low_degree.js`](verify_025_low_degree.js)
  tests the first set of point weights against lines and irreducible factors
  through degree four. It uses the genus and line inequalities to prune
  multiplicity patterns, then checks necessary linear conditions over two
  prime fields. No tested factor yields strict excess.
* [`python3 research/verify_5102_moments.py`](verify_5102_moments.py)
  gives a symmetric degree-46 pattern at the second profile. It passes the
  numerical genus, line and conic tests. At most two lines per direction
  are saturated. Adding the specified axis factors brings the formal degree
  to 172 and the weighted score to 172.0817. But the matrix of vanishing
  conditions has 1,222 rows and 1,128 columns, with rank 1,128 modulo 7.
  A nonzero maximal minor modulo 7 is nonzero over the integers. Thus this
  pattern cannot be realized by a nonzero polynomial of degree at most 46
  in characteristic zero.

The [independent Lean proof](../Erdos699/EightJetSevenApply.lean) in Section 14 uses forced lines to exclude this same pattern. It does not
exclude other multiplicity patterns, and none of the three placements is settled.

## 10. The seventeen-point case

Sections 10 and 11 describe the earlier classification approach. The
[argument in Section 15](#15-excluding-a-quartic-at-a-single-candidate)
excludes this case independently of the classification.

Suppose that a counterexample in 5102, 2015 or 1025 has exactly 17 marks.
The [row counts](../Erdos699/Eight025SeventeenShape.lean) are then very rigid.
Rows $t=0,1,2,5$ have one mark each. The four remaining rows have 13 in
total and between two and four each. Their sizes are a permutation of
$(3,3,3,4)$ or $(2,3,4,4)$.

### Why a quartic must contain the marks

* In these three placements [every row](../Erdos699/Eight025SingleMark.lean)
  has a mark $(t,s)$ for which $g=\gcd(n-t,j-s)$ satisfies
  $g^{1000000}>n^{15374}$. For a singleton the exponent on the right
  improves to $122999$.
* [A small cubic obstruction](../Erdos699/Eight025NoCubic.lean) holds even
  without the equality assumption. A nonzero integer polynomial of total
  degree at most three with absolute values at most $2^{150}$ on the
  triangular grid cannot vanish at $(n,j)$. Large divisors force
  [nine roots](../Erdos699/Eight025RichOrder.lean). To prove
  [uniqueness up to scale](../Erdos699/Eight025SmallCubicZero.lean), cancel
  the coefficient of $Y^3$ and remove two row factors. Three noncollinear
  roots force the remaining affine form to vanish identically.
* Prescribe the 13 marks on the four remaining rows and the origin.
  Center both variables at three. For each of the 15 monomials of degree
  $d\le4$, choose an integer coefficient in $[0,2^{137-2d})$.
  There are $2^{1975}$ choices. After a fixed translation each evaluation
  takes fewer than $2^{141}$ values, so the 14 evaluations have at most
  $2^{1974}$ possible records. [Subtract two coincident choices](../Erdos699/Eight025Pigeonhole.lean)
  to get a [nonzero polynomial](../Erdos699/Eight025FourteenPoints.lean)
  $P$ with $|P(n,j)|\le 2^{145}n^4$ and $|P(t,s)|\le 2^{145}$ for
  $0\le t,s\le11$.
* The divisors from those 14 marks force $P(n,j)=0$. The singleton
  bounds then [recover the other three roots](../Erdos699/Eight025AllMarks.lean).
  If the coefficient of $Y^4$ vanished, a row with four roots would give
  a factor $X-t$. The cubic quotient stays small even on the removed
  row by the identity $Q(z)=4Q(z+1)-6Q(z+2)+4Q(z+3)-Q(z+4)$.
  This contradicts the cubic obstruction. Five points with constant $s$
  or constant $t-s$ would also give a linear factor and a forbidden cubic.

Thus Lean proves that [all 17 marks and $(n,j)$ lie on one quartic](../Erdos699/Eight025SeventeenCurve.lean)
with nonzero coefficient of $Y^4$, and that each line $s=a$ or $t-s=a$
contains at most four marks.

### Which sets of marks can be excluded

For any positive integer $m$, [the line cover theorem](../Erdos699/EightLineCover.lean)
excludes a list of at most $5m$ grid lines covering every mark at least
$m$ times. A line through two distinct grid points has a nonzero integer
determinant at $(n,j)$ of absolute value at most $16n$. Each incidence
contributes the full corresponding prime powers to that determinant. The
product of all these powers, taken once per prime, exceeds $(16n)^5$.

Lean verifies [118 explicit sets](../Erdos699/EightLineCover118.lean).
Of these, 100 have a cover by five lines and 18 have a double cover by ten
lines. The theorem applies whenever every mark belongs to any one listed set.

### Checking the enumeration separately

To complete this particular classification one must show that the row,
axis and quartic conditions imply membership in this list. Two independent
calculations give the same 118 sets. Neither is used by Lean to assert
that the list is exhaustive. No bound on $n$ or $j$ enters the calculations.

1. [Explicit interpolation](verify_025_quartic.py) starts with 740,880
   choices on the four free rows, counting reflections. When the normalized
   quartic is unique, solving for the other three marks and checking both
   axes gives 112 sets. For 862 choices the first 14 points admit a family
   of normalized quartics. Testing all $862\cdot36$ completions of these
   choices gives **six more sets**. The [certificate generator](generate_line_cover_118.py)
   reproduces the Lean list and checks it against the source file.
2. [The GPU test](verify_025_supports_gpu.py) takes all 16 ordered row
   shapes without identifying reflections. Of 26,671,680 sets, 2,565,916
   pass the axis bounds. The origin sets the constant coefficient to zero.
   The [CUDA code](verify_025_supports.cu) checks the remaining 16 by 14
   evaluation matrix modulo 65,521. Full column rank rules out any
   nonzero rational solution. Exactly 118 sets survive. For each one,
   exact elimination over the rationals confirms that removing the
   $Y^4$ column preserves the rank, so its coefficient can be nonzero.

Run the following commands from the repository root with Python 3.10 or
later. Only the last command needs an NVIDIA GPU, a CUDA driver and NVRTC.
Set `NVRTC_LIB` to the shared library path if needed.

```sh
python3 research/verify_025_quartic.py
python3 research/generate_line_cover_118.py
python3 research/verify_025_supports_gpu.py
```

For 5102 alone, the [two-label condition](../Erdos699/EightLabels5102.lean)
leaves 88 of these 118 sets. The covers work without this extra condition,
so they apply to all three placements. Even a formal classification of
the 17-point case would leave larger sets to analyze.

## 11. Thirteen marks on the free rows

The same finite classification would settle a larger case. Assume that
rows 3, 4, 6 and 7 have 13 marks altogether. There is **no assumption on
the total number of marks**. Lean proves that a counterexample in any
of the three placements would then give an [unlisted seventeen-point
configuration](../Erdos699/Eight025Obstruction.lean).

### Why the extra marks can be handled

1. Keep all marks on the four free rows. On the other rows keep just
   those with $\gcd(n-t,j-s)>2^{145}$. The [row sizes](../Erdos699/Eight025FreeShape.lean)
   on the free rows are still between two and four. The [quartic argument](../Erdos699/Eight025FreeCurve.lean)
   gives a polynomial vanishing at every retained mark and ensures that
   every row still has at least one point. Its bounds imply the same
   [two axis constraints](../Erdos699/Eight025Kept.lean) as before.
2. A line cover of the retained marks would still contradict the
   arithmetic estimates. Take $m>0$ and at most $5m$ lines, each through two
   distinct triangular grid points. Let $M$ be the product of the full
   large prime powers at points hit fewer than
   $m$ times. Lean proves [the strict lower bound](../Erdos699/EightLineCoverLoss.lean)
   $M^{1000000}>n^{71910}$. The omitted factors divide a product of at
   most 36 small gcds. In fact [the argument works](../Erdos699/EightLineCoverSmall.lean)
   with any common gcd bound up to $2^{199750}$, since $36\cdot199750=7191000$
   and $n\ge 2^{100000000}$.
3. Fix any retained point. [Select one point on each occupied row](../Erdos699/Eight025Selection.lean)
   while retaining the chosen point and every free row. This gives a set
   of 17 points on the same quartic. Only the selected points on occupied
   rows can change as we vary the chosen point.
4. Among the 118 listed sets, 106 have a unique free part and the other
   twelve form six pairs. In each pair the union has 18 points. Two of
   those unions admit a single cover by five lines and four admit a double
   cover by ten lines. Lean [checks all six unions](../Erdos699/Eight025Extensions.lean)
   and verifies a common choice of cover for all listed sets with identical
   free rows. If every singleton configuration with those same free rows were
   listed, this **one fixed cover** would cover every retained point,
   contradicting step 2.

This leaves a specific finite question. Does every `Configuration` with
singletons on rows 0, 1, 2 and 5 satisfy `Listed`? The
[disjunction](../Erdos699/Eight025Obstruction.lean) does not assume an
answer. The stronger arithmetic bounds in Section 15 leave this question
about the list itself unanswered.

### Checking a single excluded configuration in Lean

The [modular test](../Erdos699/Eight025Modular.lean) works for any integer
modulus greater than one. A left inverse modulo that integer forces every
coefficient of a vanishing polynomial to be divisible by the modulus.
Dividing the coefficients and repeating gives infinite descent on a
nonzero coefficient. Alternatively, [one vector of integer weights](../Erdos699/Eight025ModularInverse.lean)
can isolate the $Y^4$ coefficient by cancelling every other monomial.
Both tests have [15-column](../Erdos699/Eight025ModularQuartic.lean)
and [14-column](../Erdos699/Eight025ModularFourteen.lean) versions.
The latter uses vanishing at the origin to remove the constant term.

For one example, run the [witness generator](emit_quartic_witness.py)
from the repository root after building the project. Add `--modular`
for a left inverse modulo 65,521, or omit `--origin` to include the
constant term. The generator writes an individual proof to standard
output. Lean checks the supplied integer identities.

```sh
example_dir=$(mktemp -d)
python3 research/emit_quartic_witness.py --origin > "$example_dir/Example.lean"
lake env lean -DwarningAsError=true "$example_dir/Example.lean"
```

All four variants use the same 17-point example by default. Checking
that example illustrates the certificate format. It leaves the global
coverage question open.

## 12. Counting rows and triples

The set in [`all_triples`](../Erdos699/EightJointTotal.lean) consists of all failures
$(n,i,j)$ with $7\le i<j\le\lfloor n/2\rfloor$. The theorem proves finiteness
as well as a bound on the natural cardinality. This distinction matters because
Lean assigns natural cardinality zero to an infinite set.

### A larger sieve on one row

Fix a failing row. For each prime $p\ge8$ dividing $\binom n8$, let $Q_p$
be the largest power of $p$ dividing one of $n,n-1,\ldots,n-7$, and put
$t_p=n\bmod p$. By [the digit lemma](../Erdos699/EightPairMass.lean),
$t_p\le7$. Every failing $j$ and its reflection $n-j$ have labels
$r_p(x)=x\bmod p\le t_p$ and satisfy $Q_p\mid x-r_p(x)$.

Take $S$ to consist of both endpoints, all failing second indices and all
their reflections. The middle is excluded, so [its size](../Erdos699/EightJointColumns.lean)
is $R=2+2J$, where $J$ counts the failing second indices in the first half.
For each prime, count ordered pairs of distinct elements with the same label
and denote this number by $C_p$. Cauchy–Schwarz gives

$$
R^2\le(t_p+1)(C_p+R).
$$

Every collision contributes $Q_p$ to the corresponding nonzero difference.
Multiplying over primes uses coprimality, then multiplying over ordered pairs
gives $\prod_p Q_p^{C_p}\le n^{R(R-1)}$. Since every $t_p+1$ divides 840,
we obtain the following [integer-weight inequality](../Erdos699/EightSplitWeight.lean).

$$
\prod_p Q_p^{\max(0,840R/(t_p+1)-840)}\le n^{840(R-1)}.
$$

A [comparison with the available prime powers](../Erdos699/EightSplitSieve.lean)
rules out $R\ge167$, giving $J\le82$. The [placement bounds](../Erdos699/EightSplitCaps.lean)
and [cell bounds](../Erdos699/EightSplitProfile.lean) use different information
about the same four small primes. The sum 1,491 of the placement bounds
counts at most one row per placement. It cannot serve as the total over all rows.

### Counting without a row cutoff

Let $x$ be the four integer levels, in millionths. Write $H(x)$ for the
largest coordinate and $P(x)$ for the largest sum over two distinct coordinate positions.
The [degree-125 argument](../Erdos699/EightSpanWeights.lean) gives

$$
343999359\le 125\sum_i x_i +17H(x)+13P(x).
$$

Every placement admits a coordinatewise majorant obtained by permuting
$(155,138,125,125)$. The last inequality follows by giving the top two
coordinates 13 extra units and the largest another 17. In 134 of the 342
cells, the [resulting lower bound](../Erdos699/EightSpanSurplus.lean)
recovers a positive common part of all four levels. This improves the
endpoint comparison and the separation between successive rows in a cell.
The [first sum](../Erdos699/EightSpanCount.lean) is 4,102.

The [next comparison](../Erdos699/EightSpanJets.lean) charges each of the
Taylor coefficients of orders zero, one and two separately. A coefficient
of order $i$ has a lower degree and retains $\max(K_p-i,0)$ local orders.
The [integer allocation](../Erdos699/EightSpanAllocation.lean) uses these
two changes together. Let $N_t$ be the resulting row cap for cell $t$ and
$J_t$ the sieve cap for one row in that cell. Lean proves
[$\sum_t N_t=3857$](../Erdos699/EightSpanTotal.lean) and
[$\sum_t N_tJ_t=127283$](../Erdos699/EightSplitTotal.lean).

The argument applies to every finite subset of the exceptional triples.
An infinite set would contain a finite subset of size 127,284, contradicting
the same bound. No numerical upper limit on $n$ follows.

### Relations between two failing columns

For a pair of allowed columns write $t=n\bmod p$, $r=x\bmod p$ and
$s=y\bmod p$. There are $\sum_{t=0}^7(t+1)^2=204$ possible triples.
Suppose $0\le a\le b$, $b>0$, $0\le 2c\le a+b$ and
$d=ax+by-cn$. Then $Q_p$ divides $ar+bs-ct-d$.
The [projection lemma](../Erdos699/EightJointProjection.lean) puts the
zero-error triples in five consecutive levels of one of $t,s,r+s-t$.
The other prime powers divide the [product of the nonzero errors](../Erdos699/EightJointErrors.lean).
For $y\ge8$ and $x+y\ne n$ the projected factors are nonzero.
Together these bounds force
[$n<\max(b,|d|)^{3000}$](../Erdos699/EightJointForm.lean).

For distinct failing indices $j<k$, the [spacing bound](../Erdos699/EightJointGap.lean)
uses the fifteen possible labels of $k-j$. The common prime at offset zero
ensures $k-j>7$. Consequently $(k-j)^{1000000}>n^{338127}$.

For $ak=bj$ with $0<a\le b$, charge the primes with $j\bmod p=0$
to $j$. The other label pairs reduce to [36 primitive directions](../Erdos699/EightJointRaysData.lean).
On each direction $(u,v)$ the first bound rules out $av=bu$.
A common multiplier 420 absorbs all possible scaling factors from 1 through 7.
With [the full product estimate](../Erdos699/EightJointRays.lean) this yields
$n^{4071909}<b^{36000000}$. In particular
[$n\gcd(j,k)^9<k^9$](../Erdos699/EightJointRaysGCD.lean).

## 13. Affine congruences on the digit set

This restriction already applies to **one** failing column. Use the origin at
offset zero and a point at offset one. For the column or reflection whose
digit vanishes at offset one, some pair among $(2,3),(4,5),(6,7)$ must occur
in full. Otherwise five labels suffice to carry all prime powers. The
offset-one point and a difference between the two selected points have
[determinant one](../Erdos699/EightJointLattice.lean). Hence if
$A t_p+B r_p+C\equiv0\pmod m$ at every digit point, then $m$ divides
$A,B,C$ separately.

There is a [quantitative version](../Erdos699/EightJointModular.lean).
For any modulus $m\ge2$, consider $r_p\equiv a t_p+b\pmod m$ or
$t_p\equiv b\pmod m$. The product $M$ of the $Q_p$ **outside** the
chosen congruence satisfies $M^{1000000}>n^{71910}$.
Reflecting the column as necessary gives an equivalent constraint on
$c t_p-r_p(x)$ with $1\le c$ and $2c\le m+1$. The label lies in
$[0,7c]$ and $7c<5m$, so the congruence allows at most five values.
For $c>7$ each such value determines $t_p$ by ceiling division.
This [projection](../Erdos699/EightJointEscape.lean) keeps all five factors
bounded by $16n$ independently of $m$. The estimate works for composite
moduli and requires no primality assumption on the slope.

## 14. Certificates in two characteristics

The degree-46 pattern in Section 9 now has an independent
[Lean proof of impossibility](../Erdos699/EightJetSevenApply.lean).
A line is forced when the prescribed orders along it exceed the remaining
degree. In characteristic seven the relevant incidences change, and
[47 forced lines](../Erdos699/EightJetSeven46.lean) suffice. The
[integer matrix of translated monomials](../Erdos699/EightJetTransfer.lean)
transfers this obstruction to every field of characteristic zero.

For a nonzero polynomial $F$ in characteristic zero, suppose that all grid
points in row $t$ have vanishing order at least $r_t$. Put
$L=r_3+r_4+r_6+r_7$. For every natural number $k$ the [truncation theorem](../Erdos699/EightJetTruncate.lean) gives

$$
kL+\min(kr_0,65)+\min(kr_1,51)+\min(kr_2,41)+\min(kr_5,22)
\le k\deg F+127.
$$

The key [degree-177 certificate](../Erdos699/EightJetCore177.lean)
uses orders $(65,51,41,44,35,22,25,22)$. Removing 127 lines leaves degree
50. After reduction modulo seven, 25 further lines leave degree 25.
Three saturated horizontal lines have first moments 45, 51 and 62.
Their second difference is nonzero modulo seven, which
[forces another line](../Erdos699/EightJetResidue.lean). The remaining
line removals give a contradiction. Moving one free order at a time
[removes the degree cutoff](../Erdos699/EightJetToCore.lean).
Applying this result to $F^k$ and filling deficient rows yields the formula.

These are restrictions on possible polynomials. The existence of a single
exceptional row in any of the five special placements remains open.

## 15. Excluding a quartic at a single candidate

Assume a failure at $(n,j)$ in 5102, 2015 or 1025. No second failure
is needed. Call a residue point $(t,s)$ **strong** when
$g_{ts}^{1000000}>n^{1997}$, with $g_{ts}=\gcd(n-t,j-s)$ as in Section 8.
The [product of the omitted gcds](../Erdos699/EightSoloPrimeStrongDefs.lean)
raised to the millionth power is at most $n^{71892}$, since there are
only 36 positions. This keeps enough of the divisibility estimates to
[force at least 13 strong marks](../Erdos699/EightSoloPrimeStrong.lean)
on the four free rows $3,4,6,7$, with at least two on each.

### Why all four vertical restrictions split

Suppose a nonzero integral polynomial $P$ of total degree at most four
satisfies $P(n,j)=0$ and $|P(x,y)|\le2^{145}$ at all integer points
$0\le x,y<12$. Every strong mark is a zero by divisibility. One free row
has at least four such marks. The [degree reduction](../Erdos699/EightSoloGridEscapeFree.lean)
then rules out a zero coefficient of $Y^4$. Each free row therefore has
at most four distinct strong marks.

At a smooth point and a point of multiplicity exactly two, respectively,
[auxiliary polynomials](../Erdos699/EightSoloGridJetApply.lean) give the
[contact estimates](../Erdos699/EightSoloGridSmooth.lean)

$$
g_{ts}^{13}\le 2^{19570} n^4,\qquad
g_{ts}^{7}\le 2^{19570} n^4.
$$

If a free row has $m$ strong marks, the [product on that row](../Erdos699/EightSoloPrimeStrongHeavy.lean)
satisfies

$$
\left(\prod_{s\text{ strong on }t}g_{ts}\right)^{1000000}>
n^{984023+1997m}.
$$

At $m=3$ the three marks cannot all be smooth. At $m=2$ either both are
singular or one has multiplicity at least three. Consequently the
[restriction to every free row](../Erdos699/EightSoloGridFactor.lean)
is the same nonzero leading coefficient times four monic linear factors,
with repeated roots allowed. All roots come from strong labels.

### A finite test with no cutoff on the candidate

For each $t$ write the four roots in increasing order with repetitions.
The [sum of the roots](../Erdos699/EightSoloMoments.lean) is affine in
$t$, and the sum of their pairwise products is quadratic. The values on
the four rows and at the origin determine the polynomial. Indeed, two
interpolants could differ only by a constant times
$(X-3)(X-4)(X-6)(X-7)$, and the origin fixes that constant.

Clearing denominators by 6048 gives [integer tests](../Erdos699/EightSoloPartial.lean)
for the $X$ derivative at repeated roots and the mixed derivative at
triple roots on row 3. Neither $Y=0$ nor $Y=X$ can contain a root on
every free row in addition to the origin. There must also be a zero at
$(1,0)$ or $(1,1)$. The [arithmetic implication](../Erdos699/EightSoloVerified.lean)
forces the tests to pass. The [kernel-checked enumeration](../Erdos699/EightSoloCurveSearch.lean)
proves they cannot pass. It runs over four sorted lists of labels in
$\{0,\ldots,7\}$ accounting for 13 through 16 distinct free marks.
This proves [the obstruction](../Erdos699/EightSoloNoQuartic.lean) for
arbitrary $n,j$ without using the classification in Section 10.

### Consequences for interpolation and prime divisors

* The free strong marks together with the origin determine a quartic
  uniquely. So do the strong marks off any line through two distinct
  grid points. These [two interpolation statements](../Erdos699/EightSoloInterpolation.lean)
  hold without a height bound on the input polynomial. A nonzero quartic
  vanishing on the specified set would give a short one with the same
  required zeros, and divisibility would force it to vanish at $(n,j)$.
* There are 15 coefficients. Hence at least 14 strong marks are on the
  free rows, and at least 15 are off any grid line. Taking a free row
  with four or more gives **at least 19 strong marks**. The [prime tests](../Erdos699/EightSoloPrimeNineteen.lean)
  give at least 19 different primes above 7 and 23 in total even after
  stripping the common part with $210^{92899998}$.
* [Fifteen marks can be selected](../Erdos699/EightSoloGridEscapeRank.lean)
  with $g_{ts}^{1000000}>n^{48723}$ and linearly independent quartic
  evaluations. To see the stronger threshold, enlarge a quartic's grid
  zero set to at least 14 points if necessary and [replace it by a short
  equation](../Erdos699/EightSoloGridEscapeWeight.lean). At most 22
  positions remain, and $22\cdot48723=1071906<1071908$. One of them
  must have the required weight. Thus no nonzero quartic can vanish at
  $(n,j)$ if $|P(t,s)|^{1000000}\le n^{48723}$ everywhere on the
  triangle $0\le s\le t<8$. A uniform bound of $2^{24361500}$ on these
  36 absolute values suffices as well.

For 5102 alone, a [common divisor for a long interval of columns](../Erdos699/EightSoloPrimeWindow.lean)
provides a separate restriction. There exists a single $d>n^2$ with
$d\mid\binom n8$, $\gcd(d,\binom nj)=1$ and
$d\mid\binom n{j-k},\binom n{j+k}$ for every $4\le k\le87{,}308{,}240$.
This covers 174,616,474 columns. A related [general divisibility](../Erdos699/EightSoloPrimeSeparated.lean)
for $0<i\le d$ and $x+d\le n$ is

$$
i\binom ni\mid \operatorname{lcm}(1,\ldots,d+i-1)
\operatorname{lcm}\left(\binom nx,\binom n{x+d}\right).
$$

The existence of even one counterexample in these placements remains open.

## 16. Excluding nineteen strong marks

The [Lean theorem](../Erdos699/EightQuintTwenty.lean) gives at least 20
strong marks for a single failure in 5102, 2015 or 1025. There is no
upper bound on the row or either index. The elimination step uses a
bounded integer relation in place of the determinant in the earlier draft.

### Producing two equations at the same candidate

There are 21 monomials of total degree at most five. Set one coefficient
to zero and let the other 20 vary independently in $[0,2^{420})$ over the
integers. At a grid point every resulting value lies in $[0,2^{440})$,
since $20\cdot7^5<2^{20}$. With at most 19 strong marks there are
$2^{8400}$ coefficient choices and at most $2^{8360}$ evaluation vectors.
Subtract two choices with identical evaluations to obtain a nonzero
polynomial $F$. [Repeat the construction](../Erdos699/EightQuintBox.lean)
with a coefficient forced to zero where $F$ has
a nonzero coefficient. This gives a second polynomial $G$, independent
of $F$ over the rationals. Both have coefficient heights at most $2^{420}$.

Let $L$ be the [product of the weak factors](../Erdos699/EightSoloPrimeStrongDefs.lean).
Each full prime power above 7 in $\binom n8$ divides $L$ or divides
$F(n,j)$ by reduction at its strong mark. Thus their product divides
$L|F(n,j)|$. Set $M=2^{425}L$. The row lower bound $n\ge2^{100000000}$
gives $M^{1000000}\le n^{71892+5}\le n^{71910}$. If $F(n,j)\ne0$,
the product of those prime powers is at most $M n^5$, contradicting
[the strict lower bound](../Erdos699/EightLineCoverLoss.lean)
$M(16n)^5$. This [forces both values to vanish](../Erdos699/EightQuintFactorForce.lean).

### Bounding a factor without a coefficient-height theorem

[Choose a prime factor](../Erdos699/EightQuintFactorCore.lean) $A$ of $F$ over the integers with
$A(n,j)=0$, and write $F=AB$. At any triangular grid point $p$, choose
a monomial of least total degree with nonzero coefficient $b$ in
$B(p+Z)$, where $Z$ consists of two variables. Its coefficient in
$F(p+Z)$ is exactly $A(p)b$. Since $b$ is a nonzero integer,

$$
|A(p)|\le 21\cdot 2^{420}\cdot 8^5<2^{440}.
$$

Here each [translated monomial](../Erdos699/EightQuintFactor.lean) has sum of absolute coefficients at
most $8^5$. By the [quartic obstruction](../Erdos699/EightSoloGridEscapeRank.lean)
the degree of $A$ is five. Hence $F$ is a constant times $A$, and $A$
cannot divide $G$ by independence and the degree bound.

### Eliminating the second coordinate

Take graded lexicographic order and write $m$ for the leading monomial
of $A$. Its total degree is five. The [three blocks](../Erdos699/EightQuintColumns.lean)
below have total degree at most 25.

| Block | Multipliers | Number of columns |
|---|---|---:|
| $F$ | All monomials of degree at most 20 | 231 |
| $G$ | The same monomials except multiples of $m$ | $231-136=95$ |
| $1$ | $1,X,\ldots,X^{25}$ | 26 |

There are 352 columns and only 351 coefficient positions. Each entry
has absolute value at most $2^{420}$. Choose one integer in $[0,2^{160000})$
per column. To encode signed sums in each position, replace the input
$x$ for a negative entry by $2^{160000}-1-x$ and use the absolute value
of the entry. This adds a fixed offset, so differences are unchanged.
Each coordinate fits in $160000+420+9$ bits. Since
$352\cdot160000>351\cdot160429$, a [collision](../Erdos699/EightQuintBoxLinear.lean)
gives a nontrivial [polynomial identity](../Erdos699/EightQuintRelation.lean)

$$
UF+VG+H(X)=0.
$$

Evaluating at $(n,j)$ gives $H(n)=0$. Each coefficient of $H$ has
absolute value at most $2^{160000}<n$. [Reduction modulo $n$ and
cancellation](../Erdos699/EightQuintElimPower.lean) give $H=0$.
Since $A$ divides $F$ but not $G$, it divides $V$. A nonzero $V$
would have a leading monomial divisible by $m$, which the second block
forbids. Hence [both multipliers vanish](../Erdos699/EightQuintElim.lean).
This [contradicts the nontrivial relation](../Erdos699/EightQuintEscape.lean).

At this stage the [prime tests](../Erdos699/EightQuintBoxTests.lean) give 20 distinct
primes above 7 and 24 distinct primes in total after stripping through
$K=92{,}899{,}998$. For every split of degrees 8, 7, 6 and 5, respectively,
the large-prime counts for the mixed products are at least 20, 19, 17 and 14.

### The unique quintic at equality

With exactly 20 strong marks, allowing all 21 coefficients still gives
one nonzero small equation, since $21\cdot420>20\cdot440$.
Its [prime factor of degree five](../Erdos699/EightQuintFactorTwenty.lean)
retains the coefficient bound and passes through both the marks and
$(n,j)$. Call this polynomial $F$ and choose $d$ with $F_d\ne0$.

Let $G$ be any integral polynomial of degree at most five through these
marks. If $F_dG-G_dF$ were nonzero, it would be an equation omitting the
monomial indexed by $d$. Of the 20 remaining coefficients, one can be
eliminated using this nonzero solution. Thus [at most 19 grid conditions
suffice](../Erdos699/EightQuintRank.lean) to enforce all the zeros for
equations omitting $d$. The first construction now gives a small
nonzero equation independent of $F$, which has just been ruled out.
Consequently [$F_dG=G_dF$](../Erdos699/EightQuintUnique.lean) with no
height restriction on $G$. This is a necessary condition at equality.

## 17. Excluding twenty strong marks

[Lean proves](../Erdos699/EightQuintTwentyOne.lean) that a failure in
5102, 2015 or 1025 requires at least 21 strong marks. Assume there are
exactly 20 and take the prime quintic $F$ of Section 16. We only count
multiplicities at strong marks. Other zeros of $F$ are allowed.

### Local orders from auxiliary polynomials of degree seven

Let $p=(t,s)$ be a strong mark and $\mu$ the least degree of a nonzero
term in $F(p+Z)$. For $\mu=1,2,3$, respectively, take $r=29,15,10$.
[Construct an auxiliary polynomial](../Erdos699/EightContact.lean) $G$ of degree at most seven supported
on the $36-6=30$ monomials that are not divisible by the leading monomial
of $F$. Impose the vanishing of all terms of degree below $r$ in

$$
G(p+Z)+U(Z)F(p+Z),\qquad \deg U<r-\mu.
$$

This gives $\binom{r+1}{2}$ equations in
$30+\binom{r-\mu+1}{2}$ unknowns. The differences between the unknown
and equation counts are 1, 1 and 3. The largest system has 435 equations,
436 unknowns and entries bounded by $2^{440}$, using the translation
estimate in Section 16. Integer choices of width $2^{200000}$ therefore
give a nonzero difference, since $435\cdot451<200000$ and each output
needs at most $200000+451$ bits after a fixed shift. If $G=0$ the least
degree of a nonzero term of $UF(p+Z)$ would be below $r$. Hence $G\ne0$.

To check [$G(n,j)\ne0$](../Erdos699/EightEscape.lean), repeat the elimination of Section 16 at degree
36. There are 703 coefficient positions, 528 multiples of $F$, 140
multiples of $G$ after deleting the multiples of the leading monomial
of $F$, and 37 pure powers. The two extra columns pay for the larger
coefficient height, since $703\cdot200012<2\cdot71000000$. The resulting
univariate coefficients have absolute value at most $2^{71000000}<n$.
If both polynomials vanished at $(n,j)$, the same leading-monomial
argument would force the entire relation to be zero.

[Substitution](../Erdos699/EightSepticLocal.lean) of $Z=(n-t,j-s)$ makes $g_{ts}^r$ divide $G(n,j)$.
Consequently

$$
g_{ts}^r\le 2^{200006} n^7,\qquad
g_{ts}^{1000000}<n^{242000\mu}.
$$

Indeed $r\mu\ge29$ and $29\cdot0.242=7.018>7+200006/100000000$.
Each free row has at least two strong marks. If their multiplicities
summed to at most four, every multiplicity would be at most three.
Their total exponent would be below $0.968$, contrary to the lower
bound $0.984023$ in Section 15. Each vertical restriction is nonzero
by primality and has degree at most five. Thus [all four restrictions split completely](../Erdos699/EightFiveSection.lean),
with the actual local multiplicities as root orders.

### Interpolation using only two further zeros

Write $R_t$ for the monic polynomial with the five roots on row $t$,
counted with multiplicity, and $K\ne0$ for the common coefficient of
$Y^5$. Thus $F(t,Y)=K R_t(Y)$. Write $S_t$ for the sum of its roots
and $P_t$ for their second elementary sum. Comparing the coefficients
of $Y^4$ and $Y^3$ gives [three relations](../Erdos699/EightFiveMoments.lean).

$$
S_6+2S_3=3S_4,\qquad S_7+3S_3=4S_4,\qquad P_7+2P_4=P_3+2P_6.
$$

Let $T=\{3,4,6,7\}$, $W(X)=\prod_{i\in T}(X-i)$, and put

$$
V_t(y)=\sum_{i\in T,\,i\ne t}\frac{10080\,R_i(y)}{(t-i)W'(i)}.
$$

These weights are [integers](../Erdos699/EightFiveValues.lean) at
$t=0,1,3,4,6,7$. Subtracting the four polar terms from $10080F/W$
leaves an affine polynomial. There is a zero at the origin and one at
$(1,u)$ for some $u\in\{0,1\}$. These determine two coefficients.
At a repeated root $(t,s)$, both $F$ and its $X$ derivative vanish.
The term indexed by $t$ vanishes identically along $Y=s$. Consequently
[the regular part at that point is zero](../Erdos699/EightFiveInterpolation.lean).
For a single integer $b$ shared by every repeated root we get

$$
K\underbrace{(V_t(s)-tV_1(u)+(t-1)V_0(0))}_{L_{ts}}+(s-tu)b=0.
$$

For two repeated roots $(t,s)$ and $(v,w)$ this implies
$L_{ts}(w-vu)=L_{vw}(s-tu)$. The [cross-product test](../Erdos699/EightFiveTest.lean)
only cancels $K$, so it is valid even if $s=tu$ or $w=vu$.

### The eight line bounds and the finite proof

Each of $Y=i$ and $Y=X-i$, for $i=0,1,2,3$, carries
[at most five units of order](../Erdos699/EightQuintLineOrder.lean).
Indeed, an identically zero restriction would give a linear factor,
and each prescribed order contributes that many roots to the
nonzero univariate restriction. [Count](../Erdos699/EightFiveLines.lean)
the four free rows with multiplicities and the two extra zeros once each.

There are 14 to 16 distinct strong marks in the free rows. The lower
bound comes from Section 15. The upper bound follows because the four
other rows each have a strong mark. [Every candidate gives a tuple](../Erdos699/EightFiveBridge.lean)
of four sorted lists of five labels satisfying the moment equations,
the cross products and the eight line bounds. Lean enumerates rows 3
and 4 and uses the moment equations to select rows 6 and 7. It checks
[coverage of both lookup tables](../Erdos699/EightFiveLookup.lean)
against the complete sorted lists. Only inclusion is required, so
extra entries or collisions cannot remove a possible solution.

[The exhaustive proof](../Erdos699/EightFiveSearch.lean) uses kernel
reduction for every group, testing both values of $u$. No tuple
survives. Only labels are enumerated. The proof is uniform in $n,j$.

The [prime counts](../Erdos699/EightFivePrime.lean) from this step are at least 21
above 7 and 25 in total, even after removing the common part with
$210^K$ for $K\le92{,}899{,}998$. For the mixed products of Section 8
the bounds for degrees 8, 7, 6 and 5 rise to 21, 20, 18 and 15.
Section 19 also excludes exactly 21 strong marks.

## 18. Earlier conditional test for 5102

This alternative route motivated Section 17. The
[occupied-row bounds](../Erdos699/EightOccupied5102.lean) are checked in
Lean under the stated singleton hypotheses. The cubic intersection
argument and the Python diagnostic below are separate research notes.
The theorem in Section 17 uses neither of them.

### The four occupied rows

For 5102 the primes $2,3,5,7$ occupy offsets $5,1,0,2$ respectively.
Each has at least one strong mark. Suppose the multiplicity sum on
a row $t$ is one. Write $P$ for the highest power of its assigned
prime dividing $n-t$. The other small-prime powers there divide 420
in product, since the differences between occupied offsets are nonzero
and at most seven. All large-prime powers there divide the product of
the gcds of the marks. Thus $n\le840P\prod_s g_{ts}$ over marked labels.
There is one smooth strong mark and at most $t$ weak marks. In the
[integer level convention](../Erdos699/NineJoint.lean), the assigned
prime's level for the nine-entry window is therefore at least
$758000-1997t-2$. This allows one unit for 840 and one for rounding.

The [pair inequalities](../Erdos699/EightPeakTable.lean) exclude
simultaneous singleton multiplicities for the following pairs. Each row
bounds the sum of the levels truncated at the two caps strictly below
the last column. The singleton bounds reach both caps in each row.

| Primes | First cap | Second cap | Strict upper bound |
|---|---:|---:|---:|
| 2, 3 | 707326 | 747391 | 1416699 |
| 2, 5 | 729987 | 756036 | 1486023 |
| 2, 7 | 732125 | 686036 | 1418161 |
| 3, 5 | 706896 | 714196 | 1420610 |
| 5, 7 | 608171 | 735316 | 1342823 |

At most two occupied rows have multiplicity sum one. The occupied
rows therefore contribute at least six, and the full sum is at least 26.

### Why only six double points are possible

For a nonzero polynomial $B$ of degree $b\le3$, let $k_p$ denote a
prescribed order, one or two, at each of at most nine selected points.
If $B$ satisfies those orders, the following intersection bound suffices.

$$
\sum_p \mu_p k_p\le 5b.
$$

Here is an elementary dimension argument over the rationals. Let $V_D$
denote the polynomials of degree at most $D$. At $D=100$ the quotient
of $V_D$ by $FV_{D-5}+BV_{D-b}$ has dimension $5b$. In fact, $F,B$
are coprime and the two summands intersect in $FBV_{D-5-b}$.
At $p$ keep Taylor terms of degrees below $R=\mu_p+k_p-1$ and
then quotient by local multiples of $F,B$. This leaves dimension at
least
$\binom{R+1}{2}-\binom{R-\mu_p+1}{2}-\binom{R-k_p+1}{2}=\mu_p k_p$.
The global quotient maps onto the direct sum of these local quotients.
For each $p$ take a linear form $L$ separating the points and multiply
by $\prod_{q\ne p}(L-L(q))^{R_q}$. This kills the other jets and is
a unit at $p$. Multiplying the desired jet by its truncated inverse
beforehand realizes that jet at $p$ in degree at most $\sum_q R_q-1<100$.

If the excess $\sum_p(\mu_p-1)$ were at least seven, choose nine
marks carrying at least seven units of excess. A nonzero cubic through
them exists by dimension, giving intersection at least 16. Thus the
excess is exactly six. If any multiplicity $\mu$ were at least three,
require the cubic to vanish twice there and once at six other marks,
including all other singular marks. This costs at most nine linear
conditions and gives intersection at least $2\mu+6+6-(\mu-1)>15$.
Hence there are six double points and fourteen simple ones. The only
possible pair of singleton occupied rows corresponds to primes 3 and 7.
The sums on rows $0,1,2,5$ are therefore $2,1,1,2$.

### Reproducible finite diagnostic

Normalize $F$ to be monic in $Y$. With $W(X)=\prod_{t=3,4,6,7}(X-t)$
and free sections $R_t(Y)$, interpolation gives

$$
\frac{F(X,Y)}{W(X)}=aX+bY+c+
\sum_{t\in\{3,4,6,7\}}\frac{R_t(Y)}{(X-t)W'(t)}.
$$

The origin is double, so its value and first derivatives determine
$a,b,c$. The [integer diagnostic](verify_quintic_5102.py) clears
denominators by 2,116,800. It checks the partial derivatives both
via the displayed formula and by directly multiplying out the
interpolant. A line containing more than five orders forces a linear
factor by restriction. Both reflected choices of labels are retained.

| Stage | Four free doubles | Five free doubles |
|---|---:|---:|
| Free row tuples with the prescribed repeat count | 10,046,176 | 27,377,280 |
| Affine first elementary sums | 25,360 | 59,172 |
| Quadratic second elementary sums | 1,324 | 2,606 |
| Required free singularities | 62 | 70 |
| Admissible labels on rows 1, 2 and 5 | 12 | 38 |
| Full assignments including occupied labels | 18 | 268 |
| Assignments with every line carrying at most five orders | 0 | 0 |

Run `python3 research/verify_quintic_5102.py` from the repository root.
These counts test only the alternative reduction in this section. The
Lean proof of the lower bound of 21 is independent of this script.

## 19. Excluding twenty-one strong marks

For each of `5102`, `2015` and `1025`, [Lean proves](../Erdos699/EightWideConclusion.lean)
that a counterexample would have at least **22 strong marks**. A strong mark
is a distinct pair $(t,s)$ from the residue construction with
$g_{ts}^{1000000}>n^{1997}$, where $g_{ts}=\gcd(n-t,j-s)$.
The theorem puts no upper bound on $n$ or $j$. It leaves the cases with
22 or more marks open.

### Why degree ten enters

With 21 points, the space of polynomials of degree at most five has
exactly as many coefficients as there are evaluations. In fact
[the evaluations determine every quintic](../Erdos699/EightFullQuint.lean).
The proof replaces a hypothetical dependence by a bounded one, then
uses the free-row test, extended to [17 distinct free marks](../Erdos699/EightMoreCover.lean).

Instead impose a double zero at every mark. Vanishing of the constant
and two linear coefficients after translation gives at most $3\cdot21=63$
conditions on 66 coefficients of degree at most ten. The
[bounded construction](../Erdos699/EightDoubleBox.lean) can even force
two prescribed coefficients to vanish. Each double zero contributes a
square of a grid gcd, counted through the prime powers belonging to the
mark. The [arithmetic estimate](../Erdos699/EightJetCharge.lean) forces
these small equations to vanish at $(n,j)$ as well.

Choose a [prime factor](../Erdos699/EightDecicRoot.lean) $F$ vanishing at
$(n,j)$. The factor-height estimate and the strong gcds force $F$ to
vanish at every strong mark. Write $d=\deg F$. Quintic interpolation
gives $d\ge6$. [Elimination](../Erdos699/EightDoubleEscape.lean) shows
that $F$ divides every small auxiliary equation used here that vanishes
at the candidate. The [residual equations](../Erdos699/EightDoubleResidual.lean)
exclude degree ten. In degree nine every mark must be a multiple point.
In degree eight the residual conics [restrict the distribution of simple
points](../Erdos699/EightDoublePattern.lean) across the four free rows.

### Simultaneous contact

Let $\mu_p$ be the least degree of a nonzero term of $F(p+Z)$.
For a set $P$ of marks, seek a single polynomial $G$ of degree at most $b$
and a separate polynomial $U_p$ for each $p\in P$, such that

$$
G(p+Z)+U_p(Z)F(p+Z)\equiv 0\pmod{(Z_1,Z_2)^{46}}.
$$

Use only monomials of $G$ outside the ideal of the leading monomial of $F$.
There are $T(b)-T(b-d)$ such monomials, with $T(a)=(a+1)(a+2)/2$.
A multiplier of degree at most $45-\mu_p$ leaves at most $46\mu_p$
net conditions at $p$. These are the two applications of the
[dimension estimate](../Erdos699/EightMultiSize.lean).

| Set $P$ | Assumption for contradiction | $b$ | Minimum surplus for $6\le d\le9$ |
|---|---|---:|---:|
| One of rows $3,4,6,7$ | $\sum_P\mu_p\le d-1$ | 45 | 10 |
| Rows $0,1,2,5$ together | $\sum_P\mu_p\le d$ | 50 | 9 |

The [block construction](../Erdos699/EightMultiContact.lean) gives
$G\ne0$. A nonzero multiplier alone would leave a nonzero term of
degree at most 45. Since $F$ cannot divide $G$, elimination implies
$G(n,j)\ne0$. Substitution gives $g_p^{46}\mid G(n,j)$ for each $p$.
Different grid gcds overlap only at divisors of 420. For at most 12 points
[combining the divisibilities](../Erdos699/EightMoreOverlap.lean) costs
at most a factor $420^{6624}$.

With $H=\prod_{p\in P}g_p$, the [height estimate](../Erdos699/EightMultiPower.lean)
gives $H^{46}\le 2^{8100000}n^b$. As $n\ge 2^{100000000}$, raising to
the millionth power makes the constant smaller than $n^{90000}$.
The [arithmetic lower bounds](../Erdos699/EightMorePoints.lean) on
$H^{1000000}$ have exponents at least $984023$ and $1098870$,
respectively. Both contradict the upper bound, since

$$
46\cdot984023>45090000,\qquad 46\cdot1098870>50090000.
$$

Restriction to a vertical line gives the reverse bound $\sum\mu_p\le d$
on each free row. Thus [each free row has total order exactly $d$](../Erdos699/EightMultiOrders.lean)
and the occupied rows together have order at least $d+1$.
[Single-point contact](../Erdos699/EightMultiSingle.lean) gives additional
lower bounds on individual occupied rows.

### Checking the remaining sections

Only occupied multiplicities are [trimmed](../Erdos699/EightWideLineTrim.lean)
to a total of $d+1$, preserving the required row minima. The four free
rows keep their actual orders. Their restrictions are now completely
split. The first sums of roots are affine in the row number and the
second power sums are quadratic. These identities allow two
[checked lookups](../Erdos699/EightDoubleApply.lean) instead of a product
of four full lists.

On each graph $Y=i$ or $Y=X-i$ the total multiplicity is at most $d$.
When equality holds, that restriction also splits. At a crossing with a
free vertical, both products of linear factors must give the same value
after multiplying by the respective leading coefficients. The coefficients
are common within each parallel family. [Cross multiplication](../Erdos699/EightWideLineCross.lean)
checks compatibility without dividing by possibly zero values.
[Reflection](../Erdos699/EightDoubleOrient.lean) exchanges the two graph
directions and preserves the necessary conditions.

The Lean kernel checks the finite sections for degrees
[6](../Erdos699/EightWideTest6.lean), [7](../Erdos699/EightWideTest7.lean),
[8](../Erdos699/EightWideTest8.lean) and [9](../Erdos699/EightWideNine.lean).
The [block join](../Erdos699/EightWideBlocks.lean) reconstructs each
complete list from consecutive pieces and a final suffix.
The [prime consequences](../Erdos699/EightWidePrime.lean) give at least
22 different primes above 7 and 26 in total, including after the stated
division by the common part with $210^K$. For $a+b=8,7,6,5$ the mixed
lower bounds are respectively 22, 21, 19 and 16.

## 20. Excluding twenty-two strong marks

The [new lower bound](../Erdos699/EightBalanceConclusion.lean) is 23 for
each of `2015`, `5102` and `1025`. Write $g_p=\gcd(n-t,j-s)$ for
$p=(t,s)$. Requiring order $m_p$ at a point costs $m_p(m_p+1)/2$
linear conditions. The [weighted interpolation lemma](../Erdos699/EightWeightedBox.lean)
allows different orders at different points. The
[divisibility estimate](../Erdos699/EightWeightedCharge.lean) controls
shared factors when multiplying powers of the $g_p$.

Suppose there are exactly 22 strong marks. The free rows are $3,4,6,7$.

* If each free row contains at most four marks, require a double zero
  at every free mark and a simple zero elsewhere. This costs at most
  $22+2\cdot16=54$ of the 55 coefficients in
  [degree nine](../Erdos699/EightBalanceNine.lean).
* Otherwise, take [two light marks](../Erdos699/EightBalancePair.lean)
  among five on one free row. Their two gcds have product at most
  $n^{400001/1000000}$. Start with order two throughout, lower the two
  orders to one and raise one large mark in row 3 to order three.
  The [new cost](../Erdos699/EightBalanceTransfer.lean) is
  $66-4+3=65$, below the 66 coefficients in degree ten.

In both cases the product forces the polynomial to vanish at $(n,j)$.
[A prime factor through that point](../Erdos699/EightBalanceCurve.lean)
must also vanish at all the strong marks. The
[quintic obstruction](../Erdos699/EightBalanceQuintic.lean) leaves
degrees 6 through 10. The last two are excluded by
[intersection bounds in degree ten](../Erdos699/EightGeoDecic.lean) and
[the degree-nine argument](../Erdos699/EightBalanceNonic.lean).
The [remaining section tests](../Erdos699/EightBalanceWidth.lean)
also give a conclusion independent of the number of marks. No nonzero
integer polynomial of total degree at most 8 and coefficient height
at most $2^{3000}$ can vanish at a candidate in these three classes.

The [prime bounds](../Erdos699/EightBalancePrime.lean) are now 23 above
7 and 27 in total. The mixed lower bounds for $a+b=8,7,6,5$ are
23, 22, 20 and 17.

## 21. The degree-thirteen test for 5102

For `5102`, the key [nonvanishing theorem](../Erdos699/EightLongConclusion.lean)
applies to any number of marks. At a counterexample, every nonzero
integer polynomial of total degree at most 13 and coefficient height
at most $2^{2710}$ has nonzero value at $(n,j)$. On any subset of
$\{0,\ldots,7\}^2$ it implies

$$
\sum_p \frac{m_p(m_p+1)}2\le104
\quad\Longrightarrow\quad
\left(\prod_p g_p^{m_p}\right)^{1000000}\le n^{13000017}.
$$

Here is how to rule out a zero. A [factor height estimate](../Erdos699/EightLongHeight.lean)
and the degree-eight test leave a prime polynomial $F$ of degree
$9\le d\le13$. Let $\mu(t,s)$ denote its order at $(t,s)$ and set
$S_t=\sum_{s=0}^t\mu(t,s)$. The [simultaneous contact argument](../Erdos699/EightLongSection.lean)
uses all positions on a row, including those with order zero. It gives
$S_3=S_4=S_6=S_7=d$. The [two intersection bounds](../Erdos699/EightContactRows.lean)
use auxiliary polynomials that do not vanish at $(n,j)$, so neither
can have $F$ as a factor. They give

$$
33S_5+77S_1+91S_0+58S_2\le76d,\qquad
55S_5+116S_1+110S_0+101S_2\le116d.
$$

Combining these inequalities with [the small-prime power bounds](../Erdos699/EightLongLimit.lean)
leaves [only degree twelve](../Erdos699/EightLongRoot.lean), with
$(S_5,S_1,S_0,S_2)=(3,4,3,4)$. Equality in the first inequality
[forces total order twelve](../Erdos699/EightGeoSignedBudget.lean) on
each of the eight lines $s=i$ and $t-s=i$ for $0\le i\le3$. It also
forces $\mu(7,0)=\mu(7,7)=0$ and

$$
\sum_{0\le s\le t\le 7}\mu(t,s)
\big(\max(0,s-4)+\max(0,t-s-4)\big)=11.
$$

The restrictions to the four free rows and the eight lines split into
linear factors. Comparing their values at crossings
[modulo seven](../Erdos699/EightGeoSignedTwelve.lean) forces positive
orders at $s=0,1,5,6$ on row 6 and $s=1,2,5,6$ on row 7.
These contribute at least $6+6=12$, contradicting the identity.

Finally, with exactly 23 marks there are between 14 and 19 free marks.
[Choosing the orders by that count](../Erdos699/EightThirteenRoot.lean)
and using a [centered basis](../Erdos699/EightCenteredSystem.lean) gives
a nonzero polynomial of degree at most 13 and height at most $2^{2700}$
vanishing at $(n,j)$. This contradicts the nonvanishing theorem.

Therefore [at least 24 strong marks](../Erdos699/EightTwentyFour5102.lean)
are necessary in `5102`, equivalently the placement with
$n\bmod9261000=5303125$. There must be at least 28 distinct prime
divisors of $\binom n8$, even after dividing out its gcd with $210^K$
for $0\le K\le92899998$. The mixed bounds become 24, 23, 21 and 18.
Section 22 strengthens these bounds without imposing a finite search
limit on $n$ or $j$.

## 22. Excluding twenty-four strong marks in 5102

Suppose there are exactly 24 strong marks. We first produce a small
equation, then contradict the possible orders of a prime factor. The
finite lists below refer to orders and supports. The argument applies
to arbitrary admissible $n,j$ in this placement.

### A small equation and its prime factor

[Centered interpolation](../Erdos699/EightGeoSignedTwenty.lean) allows
$\binom{k+2}{2}-1$ conditions for $k\le15$ and
$\binom{k+2}{2}-2$ for $16\le k\le20$. The cost in degree 20 is
$5725+229\cdot8=7557$ bits. Two free coefficients give a strict
pigeonhole inequality since $2\cdot3779>7557$.

If no such equation exists, the [free-row counts](../Erdos699/EightGeoSignedShapes.lean)
must be $4,4,5,5$ up to permutation of the last three entries, or
$4,5,5,5$, on rows $3,4,6,7$. The estimates for
[18 free marks](../Erdos699/EightTwentyFourEighteen.lean) and
[19 free marks](../Erdos699/EightTwentyFourHeavy.lean) rule out these
exceptions. Thus [a nonzero equation](../Erdos699/EightHighRoot.lean)
of degree at most 20 and coefficient height at most $2^{3825}$ vanishes
at $(n,j)$.

Independently of the number of marks, [the degree-13 test](../Erdos699/EightHighUpper.lean)
now covers coefficient height up to $2^{3840}$.
[Factoring the equation](../Erdos699/EightHighConclusion.lean) gives a
prime curve of degree $14\le d\le20$ through the same candidate.
Write $m_P$ for its orders on the strong marks, extended by zero.
[Each free row](../Erdos699/EightHighFree.lean) has total order $d$.
On an occupied row $t$ with $r$ strong marks, the
[contact bound](../Erdos699/EightHighLimit.lean) charges at most
$1997(t+1-r)$ millionths for the remaining positions.

### A discrete intersection bound

After lowering the occupied orders to one of the
[necessary patterns](../Erdos699/EightHighConfig.lean), their sum
together with the four free rows is at least $5d+2$.
Set $q=3$ for $14\le d\le18$ and $q=4$ for $19\le d\le20$.
The [auxiliary curve argument](../Erdos699/EightHighCharge.lean) proves

$$
\sum_P\big((q-1)m_P+\max(0,2m_P-2q-1)\big)
\le (d-1)(d-2)/2+12q(q-1).
$$

If the inequality fails, split the points at $m_P>q$. The count and
total order on each side give an [integer lower bound](../Erdos699/EightHighInterpolate.lean)
for the weight of a prescribed number of highest-order points. One of
the listed lower-degree interpolation problems then has more unknowns
than conditions, yet forces intersection multiplicity greater than the
product of the degrees. The prime curve cannot divide a nonzero
polynomial of smaller degree.

The [support count](../Erdos699/EightHighCounts.lean) leaves 49 cases.

| Degree | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cases | 14 | 15 | 6 | 5 | 1 | 1 | 7 |

On the four free rows, first moments vary affinely and second moments
quadratically. The [moment check](../Erdos699/EightHighScan.lean) uses
rows 3 and 4 to fix both remaining first moments. Row 6 then fixes the
second moment on row 7. Combining these identities with the eight
line bounds [excludes all 49 cases](../Erdos699/EightHighImpossible.lean).

Consequently [at least 25 strong marks](../Erdos699/EightTwentyFive5102.lean)
are necessary in this placement. The lower bound on distinct primes is
29 after removal of the gcd with $210^K$ for $0\le K\le92899998$.
For mixed products with $a+b=8,7,6,5$ the bounds are 25, 24, 22 and 19.

### A separate restriction at 5 and 7

A [permutation of the multiplicities](../Erdos699/EightNeighborPermute.lean)
preserves the good-prime rank estimate. Exchanging 4565 and 3158 in
the earlier certificate for 2 and 7 lets us use that estimate at the
poles $0,49,50$. The [real estimate](../Erdos699/EightNeighborReal57Reuse.lean)
and [denominator estimate](../Erdos699/EightNeighborDen.lean) give
[two simultaneous restrictions](../Erdos699/EightNeighbor57.lean)
in millionths. If $x_7\ge700000$ then $x_5<748637$, and if
$x_7\ge721500$ then $x_5<731511$. These restrictions apply independently
of the count of marks. Placement 5102 remains open for 26 or more marks.

## 23. A genus bound and seventeen free marks in 5102

In placement 5102 every hypothetical counterexample has
[at least seventeen strong marks](../Erdos699/EightSeventeenFree.lean)
on rows $3,4,6,7$. Also, if a nonzero integral polynomial vanishes at
$(n,j)$ and every coefficient has absolute value at most $2^{3840}$,
its [total degree is at least eighteen](../Erdos699/EightHighEighteen.lean).
Neither result assumes an upper bound on the number of marks.

### The genus bound

Let $F$ be a prime plane polynomial of degree $d\ge2$ over a field.
Prescribe lower bounds $m_i$ for its orders at distinct rational
points $P_i$. Suppose it has a further rational zero $Q$.
The [field theorem](../Erdos699/EightGenusField.lean) gives

$$
\sum_i \binom{m_i}{2}\le g=\binom{d-1}{2}.
$$

Here is the argument, including the case where $Q$ is singular.
Write $T(r)=r(r+1)/2$ and $C=T(d)-1=d(d-1)-g$.
If the bound fails, [trim the orders](../Erdos699/EightGenusNumbers.lean)
to $0\le v_i\le m_i-1$ for positive $m_i$, with
$g<S=\sum T(v_i)\le C$. Omit points of order zero.
Let $k$ be the order at $Q$ and take $r$ least with $kr\ge C-S$.
For a polynomial $G$ of degree at most $d-1$ impose order $v_i$ at
$P_i$ and order $r$ at $Q$ modulo $F$. The latter uses at most
$T(r)-T(\max(0,r-k))\le C-S$ conditions. The
[linear system](../Erdos699/EightGenusInterpolate.lean) has a solution
with $G\ne0$. Intersection with $F$ now costs at least
$2S+kr\ge S+C>d(d-1)$, a contradiction.

The [integral version](../Erdos699/EightGeoGenus.lean) applies with
$Q=(n,j)$. On at most 25 points and for every $d\ge15$,
[the resulting order sum is at most $5d+5$](../Erdos699/EightGenusTwentyFive.lean).
Use $2am\le m(m-1)+a(a+1)$ at each point with
$a=\lfloor(d+1)/5\rfloor$. More generally, the
[weighted inequality](../Erdos699/EightGenusDual.lean) permits different
integer coefficients at different points and a bound on the size of
the support.

### Excluding small equations

The [degree fourteen and fifteen proof](../Erdos699/EightHighSixteen.lean)
uses the four saturated rows and the first and second moments of the
roots on parallel lines. Missing intersections are accounted for before
applying the moment identities. For [degree sixteen](../Erdos699/EightGeoSignedAll16.lean),
the genus bound also limits the sum of squared orders. The proof splits
the possible deficits on the lines $s=i$ and $t-s=i$ and checks the
remaining integer inequalities.

For degree seventeen, the new estimates use the neighboring integers
$4374=2\cdot3^7$ and $4375=7\cdot5^4$.
The [joint inequality](../Erdos699/EightNeighbor35Second.lean) gives
$x_3<678472$ or $x_5<750000$ in millionths. Orders at most five on
row one and at most four at the origin would force $x_3\ge688937$
and $x_5\ge752737$. With the degree-87 inequality, the
[remaining lower patterns](../Erdos699/EightRefinedSeventeen.lean)
are $3556,5636,5645,6373$ in row order $5,1,0,2$.
The [first case](../Erdos699/EightGenusSeventeenAll.lean) and
[the other three](../Erdos699/EightGenusSeventeenUniform.lean) are
excluded on the full grid of 36 points. The finite checks concern the
orders and deficits of every possible curve, with no cutoff on $n$ or $j$.

### Counting the free marks

Let $f$ count free marks. With order three on every free mark and
one on every occupied mark, the score forces a small equation in
degree 12 for $f\le13$ and in degree 13 for $14\le f\le15$.
This [gives $f\ge16$](../Erdos699/EightSixteenFree.lean).
For $f=16$, any three free marks have total score at most $974636$,
so the [only possible row counts](../Erdos699/EightFreeShape.lean)
are $4,4,4,4$.

More directly, when $f=16$, start at order four on the free marks
and raise the nine heaviest to five. Among the occupied marks choose
a triple containing rows zero and one. Its
[total score is at least $450000$](../Erdos699/EightOccupiedMass.lean).
Assign orders $3,3,2$ in decreasing order of score and one elsewhere.
The cost is at most $205+15+9=229$, forcing an equation of degree at
most 20. For a prime factor through the candidate, apply the genus
bound with chord parameter four on the free rows and parameters
$3,2,1,0$ on rows $0,1,2,5$. All the possible occupied orders in
degrees 16 through 20 [violate the bound](../Erdos699/EightFreeGenus.lean).
This proves $f\ge17$. Section 28 excludes equality at 25.

## 24. Necessary conditions at twenty-five strong marks in 5102

At exactly 25 strong marks, [at least 18 are free](../Erdos699/EightEighteenFree25.lean).
The [nonvanishing theorem](../Erdos699/EightHighTwentyAt25.lean) covers
total degree at most 19 with the same coefficient bound $2^{3840}$.
Section 28 uses these restrictions to exclude this case.

### Counting free marks

Suppose 17 marks are free and eight are occupied. Give each free mark
order four and each occupied mark order two. Raise rows zero and one to
order three. The [peak inequalities](../Erdos699/EightPeakSeventeen5102.lean)
allow either raising a free mark to order five or raising the origin to
order four. In the former case set aside five marks from one long free
row before choosing the heaviest of the remaining twelve. Each choice
costs at most 208 conditions and forces an equation of degree at most
19. The [genus bound at 17 free marks](../Erdos699/EightFreeGenus25.lean)
excludes the prime factor through the candidate.

### Excluding degrees eighteen and nineteen

Assume at most 25 marks and allow any free count. In row order $5,1,0,2$,
the remaining lower bounds for the four row sums are $4556,5555,5646$
in [degree 18](../Erdos699/EightHighNineteenAt25.lean) and
$4656,5655,5746,6565,6737$ in [degree 19](../Erdos699/EightHighTwentyAt25.lean).
Genus, line sums and moment tests exclude the remaining order vectors.
The finite checks concern multiplicities, with no limit on $n$ or $j$.

For $21\le k\le35$, write $m_P$ for any assigned nonnegative orders and
$w_P$ for the scores. Under the same 25-mark cap, Lean proves the
[following implication](../Erdos699/EightRaisedCap25.lean).

$$
\sum_P \binom{m_P+1}{2}\le20k-171
\quad\Longrightarrow\quad
\sum_P m_P w_P\le 10^6 k+136.
$$

If the score were larger, [two interpolations](../Erdos699/EightRaisedRoot.lean)
would give a prime factor of degree at most 19 through the candidate.
The second interpolation omits multiples of a chosen leading monomial.

### Pairs of marks

At up to 29 strong marks the [sum of any two scores](../Erdos699/EightPairCap29.lean)
is at most $987350$. In degree 15 assign order seven to the pair and two
elsewhere. With 29 marks keep a mark of least remaining score at order one.
A free row with only two marks exceeds this bound, so every free row
has at least three.

## 25. Degree twenty without a mark cap in 5102

The [uniform nonvanishing theorem](../Erdos699/EightUniformTwenty.lean)
has no hypothesis on the number of strong marks. In a counterexample
in placement 5102, every nonzero polynomial in two variables with
integer coefficients of absolute value at most $2^{3840}$ and total
degree at most 20 has nonzero value at $(n,j)$.

### The larger row bound

The [modular inverse argument](../Erdos699/EightHeightLarge.lean)
raises the lower bound for $n$ from $2^{500000000}$ to $2^{1100000000}$
in 5102, 2015, 1025 and 0216. The five steps end at exponents
588, 690, 810, 950 and 1100 million. In the
[last step](../Erdos699/EightHeightBand1100.lean), splitting a factor
into two parts and reducing before recombination keeps the intermediate
integers small. Lean verifies the modular product identity for all inputs.
The chain excludes a bounded interval and is used only to obtain a
lower bound. The rest of the argument applies to arbitrarily large rows.

### Three degrees

The [elimination argument](../Erdos699/EightLargeEscape.lean) now
permits a second polynomial of degree up to 1000 with coefficients of
absolute value up to $2^{54000000}$. This improves the
[contact estimates on occupied rows](../Erdos699/EightLargeSection.lean).
As before, record the sums of multiplicities on rows $5,1,0,2$.

* In degree 18 [only $(5,5,5,5)$ could remain](../Erdos699/EightExactEighteen.lean).
  The new estimates force the levels at 3 and 5 to be at least
  710870 and 714177. The sum after truncation at 706896 and
  714196 is at least 1421073, contradicting the strict upper bound
  1420610.
* In degree 19 [the exact vectors](../Erdos699/EightLargeClassify.lean)
  are 5656, 5746, 6565 and 7483. In degree 20 they are 5756, 6747
  and 7484. The [seven exclusions](../Erdos699/EightGeoSignedWide1920.lean)
  all allow the full grid.

For $21\le k\le35$, any nonnegative orders with
$\sum_P\binom{m_P+1}{2}\le21k-190$ now satisfy
$\sum_P m_P w_P\le10^6 k+136$ for every number of marks.
Otherwise [two interpolations](../Erdos699/EightRaisedComplete.lean)
force a prime factor of degree at most 20 with coefficient bound
$2^{4000}$. The proof excludes that factor directly.

### Free rows

Every free row [contains at least three strong marks](../Erdos699/EightThreeEach.lean).
The tight case is row three. Keep its higher-scoring mark, and lower
the order on six other rows along a line through this mark. The loss
of score is at most 502007, which leaves enough for the degree-17
contradiction. For row four, [using both directions together](../Erdos699/EightProjectedFour.lean)
gives at least four marks.

With exactly 25 strong marks, [each free row has at least four](../Erdos699/EightTripleAt25.lean).
If 18 are free, the [counts on rows zero, one, two and five](../Erdos699/EightFree18At25.lean)
are $(1,2,2,2)$ or $(1,2,3,1)$. These restrictions leave 5102 open.

## 26. Four strong marks on every free row in 5102

For a putative counterexample in 5102, [each of rows 3, 4, 6 and 7 has
at least four strong marks](../Erdos699/EightAllFour.lean). In particular
the set on row 3 is exactly $\{0,1,2,3\}$. There is no assumption on
the total number of marks.

[Row 4](../Erdos699/EightProjectedFour.lean) was already known. For
each remaining row, suppose it has just three marks. On rows 6 and 7,
[projections in two directions](../Erdos699/EightProjectedCenter.lean)
leave only $\{2,3,4\}$ on row 6 and that set or its reflection on row 7.
On row 3 all four triples are considered.

In each case a [degree-29 construction](../Erdos699/EightCentralHorner.lean)
uses at most 460 conditions and scores more than 29000136. The space
has dimension 465. Avoiding the leading multiples of a factor of degree
at least 28 costs at most three more dimensions. A second interpolation
therefore [forces a prime factor of degree at most 27](../Erdos699/EightCentralFactor.lean)
through $(n,j)$, with coefficient bound $2^{4000}$.

[Contact of order 900](../Erdos699/EightExtendedFree.lean), with
auxiliary degree $879+2r$ for $r$ marks, forces the multiplicities on
each free row to sum to the full degree $d$. The resulting contradictions
use the genus bound and the moments of these four sections.

* [Row 6](../Erdos699/EightCentralSix.lean) gives a linear form of
  squared norm 2202 whose value is at least $50d$.
* [Row 7](../Erdos699/EightCentralSeven.lean) uses the additional
  [strict half-degree bound](../Erdos699/EightExtendedPair.lean)
  on the sum of the orders on rows 0 and 1.
* [Row 3](../Erdos699/EightCentralThree.lean) uses the
  [lower bounds for the four occupied rows](../Erdos699/EightExtendedCases.lean)
  for $21\le d\le 27$ and rules out a missing position.

These arguments apply to the curves forced by the three-mark
hypothesis. They leave the general 5102 case open.

## 27. Degree twenty-one in 5102

For a hypothetical counterexample in placement 5102,
[`degree_twentyone`](../Erdos699/EightUniformTwentyOne.lean) excludes
every nonzero polynomial in two variables over the integers of total degree
at most 21 and coefficient magnitudes at most $2^{3848}$ through $(n,j)$.
The number of strong marks is unrestricted.

* [Factor heights](../Erdos699/EightCenteredFactor.lean) use the 33 nodes
  from $-16$ to $16$ in each variable. Translating a polynomial of degree
  at most 32 costs at most 140 bits. Interpolation costs at most 12 more.
  This leaves the chosen prime factor within the $2^{4000}$ bound.
* The [weighted bound](../Erdos699/EightHighTotal5102.lean) and the
  [order restrictions](../Erdos699/EightExactProfile21.lean) leave nine
  possibilities in degree 21. In row order $(5,1,0,2)$ these are
  `5667`, `5757`, `6847`, `7494`, `7666`, `7756`, `8493`, `6666` and `6756`.
* For [the last profile](../Erdos699/EightGeoSignedWide21R6756.lean),
  the linear constraints can leave integer vectors on the boundary.
  A [sum of squares bound](../Erdos699/EightGeoSignedSphereChart.lean)
  exhausts the residual multiplicities. The
  [crossing tests for the symmetric deficit](../Erdos699/EightGeoSigned21Last.lean)
  then rule out the corresponding curve. This finite step concerns
  multiplicities on a fixed grid and places no upper bound on $n$ or $j$.

For $24\le k\le32$, [the resulting score bound](../Erdos699/EightBeyondScore.lean)
is $10^6 k + 136$ whenever the sum of triangular costs is at most
$22k-210$. A separate [small-prime correction](../Erdos699/EightFrobGain.lean)
retains contributions from primes at most the determinant parameter.
These results leave the existence of a counterexample in 5102 open.

## 28. Excluding twenty-five strong marks in 5102

[The new bound](../Erdos699/EightTwentySix5102.lean) is 26 strong marks
and 30 distinct prime divisors of $\binom n8$. The second bound persists
after dividing by $\gcd(\binom n8,210^K)$ for $K\le 92{,}899{,}998$.
The argument below assumes exactly 25 strong marks. It is uniform in $n,j$.

1. [Counting the active positions of a curve](../Erdos699/EightActiveTwentyFive.lean)
   rules out the prime factors of degree 10 through 27 that would arise
   from a degree 29 interpolation of score greater than $29{,}000{,}136$
   at triangular cost at most 460. This gives an upper bound on every
   choice of orders satisfying that budget.
2. [On a row](../Erdos699/EightBalancedOrders.lean) with $q$ marks,
   split the requested total order as $m=bq+r$, with $0\le r<q$.
   Give all marks order $b$ and raise the $r$ heaviest by one. The cost
   is $qb(b+1)/2+r(b+1)$ and the weighted score is at least $m/q$ times
   the row score. The common denominator 840 handles every possible $q$.
   [Combining all eight rows](../Erdos699/EightBalancedPrice.lean)
   gives a lower bound on a linear form in the four prime exponents.
3. [The count restrictions](../Erdos699/EightBalanceTwoCounts.lean)
   leave 76 vectors. Nonnegative integer combinations of inequalities
   exclude 63. [Additional arithmetic bounds](../Erdos699/EightShapePrices25.lean)
   exclude 11 more. The two remaining vectors, in order of rows 0 to 7,
   are `12145255` and `12245155`.
4. For [the first vector](../Erdos699/EightClippedSingleton.lean), the
   single mark on row 2 is either central or at an end. Each choice gives
   a projection onto lines of constant $s$ or $t-s$. For
   [the second vector](../Erdos699/EightClippedTwin.lean), there are
   $3\cdot6\cdot21\cdot56=21{,}168$ supports. The
   [coverage check](../Erdos699/EightTwinCover.lean) and the
   [central pair](../Erdos699/EightTwinCenter.lean) exhaust them.
   When several interpolations are combined, [each pays its own
   triangular cost](../Erdos699/EightClippedPlans.lean).

The finite checks here concern supports in the 36-point triangle.
The proof leaves 26 through 36 marks open.

## 29. One degree-22 profile and two excluded layouts in 5102

Suppose a prime polynomial of total degree 22 with coefficients bounded
in absolute value by $2^{4000}$ vanishes at a candidate $(n,j)$. Write
$(a,b,c,d)$ for the sums of its local orders on rows $5,1,0,2$, respectively.
These sums include points without a strong mark.

[Variable contact orders](../Erdos699/EightVariableEstimate.lean) impose
order 28 on the four free rows and an independent order on one occupied
row. For a local order $m$, the multiplier has $T(k-m)$ coefficients,
where $T(r)=(r+1)(r+2)/2$. A [supporting line through two consecutive
integer arguments](../Erdos699/EightVariableColumns.lean) bounds the
sum using only the row total.

[Seven parameter choices](../Erdos699/EightVariablePrice22.lean) exclude
each pair of simultaneous inequalities below.

| First inequality | Second inequality |
|---|---|
| $a\le6$ | $c\le4$ |
| $a\le7$ | $b\le5$ |
| $c\le4$ | $d\le7$ |
| $b\le4$ | $c\le9$ |

The two intersection bounds now leave [seven vectors](../Erdos699/EightVariableProfiles22.lean).
The genus inequality, line moments and compatibility of the restrictions
at crossings then [leave only $(6,7,5,7)$](../Erdos699/EightSingleProfile22.lean).
This reasoning works for any number of marks.

Independently, list the marked offsets on rows 0 through 7 with a slash
between rows. Two excluded layouts are `0/01/02/0123/01234/12/12345/23456`
and `0/01/02/0123/01234/34/12345/12345`.
There are 1326 monomials of degree at most 50. The [chosen multiplicities](../Erdos699/EightJetExampleCBase.lean)
impose 1324 local Taylor conditions. Over $\mathbb F_{1009}$ a sequence of
56 lines and 23 explicit interpolation witnesses proves surjectivity.
Two solutions of the homogeneous conditions have coprime leading forms.
[Integral lifting](../Erdos699/EightJetIntegralPair.lean) preserves those
forms up to nonzero scalars modulo 1009. [Eliminating the leading terms](../Erdos699/EightTopEscape.lean)
rules out simultaneous vanishing at such a large point.
The [score bound](../Erdos699/EightJetExampleC.lean) of $50{,}001{,}827$
gives the [contradiction for both layouts](../Erdos699/EightJetExcludeC.lean).
The finite field calculations certify identities used for all candidate
rows. Other 26-mark layouts remain open.

## 30. Degree 24 in 5102

The [last profile in Section 29](../Erdos699/EightLastPair22.lean) forces
levels of at least 674086 and 767299 for 3 and 5. Entry 720 excludes this pair.
[Joint estimates](../Erdos699/EightHigherProfiles.lean) leave six profiles in
[degree 23](../Erdos699/EightUniformTwentyThree.lean) and four in
[degree 24](../Erdos699/EightUniformTwentyFour.lean). Eliminating all ten
gives nonvanishing at $(n,j)$ with coefficient bound $2^{3848}$ for nonzero
integer polynomials of total degree at most 24, regardless of the mark count.

The offsets [2 on row 4](../Erdos699/EightJetStrongFour.lean),
[3 on row 6](../Erdos699/EightJetStrongSix.lean) and
[3 and 4 on row 7](../Erdos699/EightJetStrongSeven.lean) are forced.
The [row-count exclusion](../Erdos699/EightJetExclude74.lean) covers all
3150 layouts of $(1,2,1,4,5,2,7,4)$. Other 26-mark layouts remain open.

## 31. Degree 27 in 5102

Suppose a counterexample has placement $(5,1,0,2)$. Every nonzero
$G \in \mathbb Z[X,Y]$ of total degree at most 27 with
$|[X^aY^b]G|\le 2^{3848}$ for all $a,b$ satisfies $G(n,j)\ne0$.
The proof passes to a prime factor vanishing at $(n,j)$, for which
the coefficient bound is $2^{4000}$. It works for every mark count.

The [joint contact estimate](../Erdos699/EightVariableTogether.lean)
allows different orders $u_p=v_p+1$ on the four occupied rows.
Write $x_p$ for the level of prime $p$. Whenever the dimension and
height checks in `Together.valid` hold for auxiliary degree $b$, one has

$$
112\cdot999999+999998\sum_p u_p
<70000+10^6 b+\sum_p u_p x_p.
$$

The [profile $(6,8,6,8)$](../Erdos699/EightTogether25.lean) would give this
inequality with $u=(524,28,804,28)$ and $b=456$. But $x_2<747000$,
$x_5<756742$ and $\sum x_p\le2872500$ give a contradiction. The
[profile $(7,9,5,8)$](../Erdos699/EightTogether7958.lean) uses three choices of
orders, splitting the range of $x_5$ at 797369 and 799586.

| Prime degree | Profiles after the first cuts | Removed by pair tests | Other arithmetic exclusions | Excluded by local orders |
|---|---:|---:|---:|---:|
| [25](../Erdos699/EightUniformTwentyFive.lean) | 8 | 1 | 2 | 5 |
| [26](../Erdos699/EightUniformTwentySix.lean) | 10 | 4 | 0 | 6 |
| [27](../Erdos699/EightUniformTwentySeven.lean) | 16 | 6 | 2 | 8 |

[Two arithmetic exclusions](../Erdos699/EightTogether27.lean)
in the last row concern $(7,9,6,9)$ and $(8,8,8,7)$.
These finite lists classify multiplicities for arbitrary $n,j$.

Independently, [a degree-39 interpolation and its reflection](../Erdos699/EightJetStrongFlankSeven.lean)
force at least one of $(7,2)$ and $(7,5)$ to be strong. Both $(7,3)$
and $(7,4)$ were already required. The placement itself remains open.

## 32. Counting 26 strong marks in 5102

Let $q_t$ count the strong marks on row $t$. If the total is 26, then
$q_0=1$, $q_3=4$, and each free row has at least four marks. Every
other row has between 1 and $t+1$ marks. These constraints give 161
vectors. Three arguments reduce this list.

1. For any support in the grid and multiplicities $m_P$ of total cost
   $\sum_P m_P(m_P+1)/2\le460$, the [weighted score](../Erdos699/EightUniformCap29.lean)
   is at most $29{,}000{,}136$. Any excess would force a prime polynomial
   of degree at most 27 through $(n,j)$, contradicting Section 31.
   Distributing orders as evenly as possible within each row and combining
   the resulting inequalities with [upper bounds on the four levels](../Erdos699/EightBalance26Bounds.lean)
   excludes 92 vectors in four groups of 23.
2. The [earlier exclusion](../Erdos699/EightJetExclude74.lean) of $(1,2,1,4,5,2,7,4)$
   removes one more, leaving [68 vectors](../Erdos699/EightBalance26.lean).
3. If neither row 1 nor row 2 is full, reflection allows us to suppose
   that $(1,0)$ is missing. The missing position on row 2 would have to
   be $(2,0)$, $(2,1)$ or $(2,2)$. The [three interpolation tests](../Erdos699/EightJetNearRows.lean)
   rule out all of them. Hence $q_1=2$ or $q_2=3$. This leaves
   [46 vectors](../Erdos699/EightShortRows26.lean).

The short-row alternative holds for any total. Another [restriction on
row 6](../Erdos699/EightJetSixWindow.lean) also works without fixing the total.
If $q_6=4$, offsets 2, 3 and 4 are strong. If additionally $q_7\le5$,
the four offsets are $1,2,3,4$ or $2,3,4,5$. These are necessary conditions.
The case of exactly 26 marks remains open.

## 33. Two marks on each of rows 2 and 5

Every row has at least one strong mark. If a row has just one, reflection
of the grid sends its label $s$ to $t-s$. For [row 2](../Erdos699/EightJetStrongTwo.lean)
this leaves labels 0 and 1 to test. For [row 5](../Erdos699/EightJetStrongFive.lean)
it leaves 0, 1 and 2. The interpolation certificates forbid each singleton
and its reflection. The argument makes no assumption on the total count.

For exactly 26 strong marks, imposing $q_2,q_5\ge 2$ on the 46 vectors
from Section 32 leaves [15 vectors](../Erdos699/EightMiddleRows26.lean).
The count is an upper bound on possible row patterns. None of these
tests establishes that a surviving pattern occurs.

A separate [estimate at 3 and 5](../Erdos699/EightNeighbor35Third.lean)
shows that $x_3 < 670876$ or $x_5 < 770656$ for any counterexample
in placement 5102. The proof uses the existing rank estimate with a
new bound on the three real integrals. The count of 15 does not rely
on this additional estimate.

## 34. A 7-adic restriction on both columns

Write $[z]_7=7^{v_7(z)}$ and $A(x)=[x(x-1)(x-2)]_7$. In placement
5102, [the two column bounds](../Erdos699/EightSevenPower5102.lean) give

$$
[\tbinom{n}{j}]_7>n^{0.6227},\qquad
A(j),A(n-j)<n^{0.2219}.
$$

The 7-part of the peak at $n-2$ is at most $n^{0.8446}$.
Its residual factor divides the binomial coefficient and exceeds
$n^{0.6227}$. At the next power of 7 above the shared factor, neither
column can have residue 0, 1 or 2. At most one of three consecutive
integers is divisible by 7. This controls each falling product by the
shared factor. In particular, [the product of the two 7-parts](../Erdos699/EightSevenSquare5102.lean)
satisfies $(A(j)A(n-j))^2<n-7$, whereas $n<[\binom nj]_7^2$.
The [column argument for 1302](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/index_8_carry_constraint)
motivated checking this related conclusion for 5102.

The [new rank estimates](../Erdos699/EightNeighborHighRank.lean) also give
[a joint restriction](../Erdos699/EightNeighborHighScale.lean). If
$x_5\ge771214$, then $x_7<684724$ and $x_3<670719$.

### Row six and the four variable rows

An independent [degree-55 interpolation test](../Erdos699/EightJetRimCenterSix.lean)
forces positions 2 and 4 on row 6 for every total mark count.
Position 3 was [already forced](../Erdos699/EightJetStrongSix.lean).
[Grouped checks](../Erdos699/EightJetBatchLine.lean) verify the same
coefficient equalities using a certified table of binomial coefficients.

The [counting lemma](../Erdos699/EightJetCountBridge.lean) considers rows
2, 5, 6 and 7. Under its explicit hypotheses their counts either sum
to at least 15 or equal $(2,2,5,5)$. The [reduction to 27 marks](../Erdos699/EightJetFourRowTarget.lean)
takes further row conditions as hypotheses. A proof of all these
conditions for 5102 is still needed.

## 35. Filling row 4 in 5102

[All five positions in row 4](../Erdos699/EightJetFilledFour.lean) are strong.
The central position was already known. The new tests exclude a missing
endpoint or a missing neighbour of the centre, in either orientation.
This holds for any total count. At exactly 26 marks it leaves
[nine row-count vectors](../Erdos699/EightFullFourth26.lean) from the
15 in Section 33. Writing the counts on rows 0 through 7 in order, these are

$$
11345255,\ 11345264,\ 12245246,\ 12245255,\ 12245264,\
12245345,\ 12245354,\ 12345245,\ 12345254.
$$

### A stronger bound on the two columns

Combining the existing weighted level bound $185750000$ with the degree-87
estimate gives a [higher lower bound on the column](../Erdos699/EightColumnHigh5102.lean)
and tighter control of the powers shared with it. In particular,
$j^{1000000}>n^{968387}$, an improvement on the exponent 957001.
The upper exponent for the product of the four shared powers drops
from 113361 to 83342 on the same scale. The 7-part has weight 58, so
its upper exponent is only 47419.

In the notation of Section 34 this gives
$A(j),A(n-j)<n^{0.047419}$. The [joint tenth-power bound](../Erdos699/EightSevenTenth5102.lean)
is therefore

$$
(A(j)A(n-j))^{10}<n-7.
$$

Finally, using separate heights for the real and denominator estimates
[sharpens two arithmetic bounds](../Erdos699/EightNeighborShiftedScale.lean).
If $x_5\ge771239$ then $x_7<684676$ and $x_3<670676$.

## 36. Rows 1, 6 and 7 in 5102

Suppose row 6 has at most four strong marks and row 7 has at most five.
Enlarge the two sets of marked positions to sizes four and five. The first
set must include position 3, and the second must include 3 and 4. There
are $\binom63\binom63=400$ pairs of enlarged sets. For each pair,
[one of thirteen tests or its reflection](../Erdos699/EightJetFourFive.lean)
rules out the missing positions. Positions absent from an enlarged set
were also absent before enlargement. Thus $q_6\le4$ implies $q_7\ge6$.

Independently, [the test for position $(1,0)$](../Erdos699/EightJetFill10Price.lean)
and its reflection force [both marks on row 1](../Erdos699/EightJetFilledOne.lean).
Both restrictions hold for any total. At exactly 26 marks the first leaves
[seven of the nine vectors](../Erdos699/EightSevenRows26.lean) in Section 35.
The second removes the two starting with 11, giving the following
[five necessary possibilities](../Erdos699/EightFiveRows26.lean).

$$
12245246,\quad 12245255,\quad 12245264,\quad 12245354,\quad 12345254.
$$

### Recovering the shared powers on either side

For a prime $p$ with offset $t$ put

$$
B_p(x,t)=\max_{1\le k\le t+1}v_p\left(k\binom{x}{k}\right).
$$

If the shared order $a$ is below the peak order, then
[the two maxima](../Erdos699/EightPrefixOrders.lean) satisfy
$B_p(j,t)=B_p(n-j,t)=a$. The first carry beyond $a$ excludes
$p^{a+1}$ from each of the $t+1$ consecutive factors on either side.
For each $k$, the carry levels in Kummer's formula lie in $(v_p(k),a]$.
This bounds the order of $k\binom{x}{k}$ by $a$. Conversely, an offset
$u$ attaining the shared order gives the factor $x-u$ in
$(u+1)\binom{x}{u+1}=(x-u)\binom{x}{u}$. The reflected offset is $t-u$.

In 5102, 2015 and 1025 all four peaks meet the strict order hypothesis.
Choose $y_p$ independently from $j$ and $n-j$ at each prime. The
[product of the four powers](../Erdos699/EightPrefixMass.lean) is
exactly the shared mass. In 5102 this gives

$$
\prod_{p\in\{2,3,5,7\}}p^{B_p(y_p,t_p)}<n^{0.083342}.
$$

[Five simultaneous inequalities](../Erdos699/EightNeighborInterior.lean)
also rule out twenty upper regions of the level vector. A
[second estimate at 5 and 7](../Erdos699/EightNeighborReal57Reserve.lean)
gives $x_5<771225$ or $x_7<684488$. Other level vectors remain possible.

## 37. Ten marks on the last two rows

In 5102 the last two rows satisfy $q_6+q_7\ge10$ for every total.
If $q_6=4$, Section 36 gives $q_7\ge6$. If $q_6=5$,
[a new interpolation test and the reflected cases](../Erdos699/EightJetRimDirect.lean)
give $q_7\ge5$. For $q_6\ge6$, four marks on row 7 suffice.

Each mark comes from a prime at least 11. Distinct marks in one row
require distinct primes, and the consecutive integers $n-6$ and $n-7$
are coprime. Hence their [product has at least ten distinct prime
factors of size at least 11](../Erdos699/EightLastPairPrimes.lean).

There is also an [independent implication](../Erdos699/EightJetSecondSeventh.lean)
$q_2\le2\Rightarrow q_7\ge5$. It uses the two central marks of row 7
and a mark at position 2 or 5. For each way of choosing two positions
on row 2 and four on row 7 that meets these requirements, one of five
forbidden sets of missing positions or its reflection applies.

At exactly 26 marks, the four full rows contribute 12 and rows 2 and 5
each contribute at least two. Equality forces $q_2=q_5=2$ and $q_6+q_7=10$.
The second implication removes $(q_6,q_7)=(6,4)$, leaving
**12245246** and **12245255**. A separate [proof of these two possibilities](../Erdos699/EightTwoRows26.lean)
uses only [conditional bounds for row 7](../Erdos699/EightJetRimSeven.lean).

The [initial row bounds](../Erdos699/EightAllTotals5102.lean) and
[the two new inequalities](../Erdos699/EightRimTotals5102.lean) give the
following numbers of row-count vectors. The list counts necessary
patterns, without claiming any is realized by a counterexample.

| Total marks | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Before | 5 | 12 | 20 | 27 | 31 | 30 | 24 | 16 | 9 | 4 | 1 |
| After | 2 | 8 | 16 | 23 | 28 | 29 | 24 | 16 | 9 | 4 | 1 |

## 38. A single row vector at 26 marks

The [joint test on rows 2 and 6](../Erdos699/EightJetTwoSix.lean) proves
$q_2\le2\Rightarrow q_6\ge5$. If we had both
$q_2\le2$ and $q_6\le4$, we could enlarge the sets of strong marks to
sizes 2 and 4. The second set contains position 3. This gives
$\binom32\binom63=60$ pairs of sets. Eight forbidden patterns of missing
positions and their reflections cover all 60.

Consequently [12245246 is excluded](../Erdos699/EightUniqueRows26.lean),
leaving **12245255** at exactly 26 marks. This fixes the row counts but
still permits multiple choices of positions within the rows. The same
implication works for [all totals](../Erdos699/EightLastTotals5102.lean).
At 27 marks the six vectors are
12245256, 12245265, 12245355, 12345246, 12345255 and 12345264.

## 39. Excluding exactly 26 strong marks

Section 38 leaves the counts $(2,2,5,5)$ on rows 2, 5, 6 and 7.
The [four-row exclusion](../Erdos699/EightJetNarrow.lean) also rules
out smaller sets of marks on these rows. Enlarge the sets to those four
sizes. Row 6 must include positions 2, 3 and 4, and row 7 must include
positions 3 and 4.

1. Temporarily omit row 5. The other three sets have
   $\binom32\binom42\binom63=360$ possible layouts. The first family
   of interpolation tests covers all but two reflected layouts.
2. Restoring the two marks on row 5 gives $\binom62=15$ possibilities
   for each layout. Two further tests cover 28 of the 30 cases, and
   the [remaining test](../Erdos699/EightJetNarrowExample.lean)
   covers the last reflected pair.

The [finite part](../Erdos699/EightJetNarrowCover.lean) ranges only over
sets of positions. The interpolation inequalities apply to arbitrary
$n,j$ under the original counterexample assumptions.

The [result for 5102](../Erdos699/EightTwentySeven5102.lean) is at least
27 strong marks and at least 31 distinct prime factors of $\binom n8$.
Both conclusions are necessary conditions. The six possible row vectors
at exactly 27 marks still require separate arguments.

## 40. Three row vectors at 27 marks

Three implications in 5102 remove three of the six row-count vectors
listed in Section 38. The implications themselves apply at every total.

| If | Then | Vector excluded at 27 |
|---|---|---|
| $q_2\le2$ and $q_6\le5$ | [$q_7\ge6$](../Erdos699/EightJetDirectNarrow.lean) | 12245355 |
| $q_6\le4$ | [$q_7\ge7$](../Erdos699/EightJetSevenForFour.lean) | 12345246 |
| $q_6\le6$ | [$q_7\ge5$](../Erdos699/EightJetRimEndpoint.lean) | 12345264 |

The first implication does not use row 5. The [remaining vectors](../Erdos699/EightThreeRows27.lean)
are **12245256**, **12245265** and **12345255**. The corresponding counts
on rows 2, 5, 6 and 7 are $(2,2,5,6)$, $(2,2,6,5)$ and $(3,2,5,5)$.
The theorem `twenty_eight_of_three` still has three explicit hypotheses, one
for each of these possibilities. It does not establish a lower bound of
28 unconditionally.

## 41. The ends of row seven

Let $S_t$ be the set of positions of strong marks in row $t$. In placement
5102, [a degree-52 interpolation](../Erdos699/EightJetLater505154556066707176Price.lean)
gives the following [restriction](../Erdos699/EightMiddleSeventh.lean) at every total.
If $S_5\subseteq\{2,3\}$ and $S_6\subseteq\{1,2,3,4,5\}$, then

$$1\in S_7\quad\text{or}\quad 6\in S_7\quad\text{or}\quad \{0,7\}\subseteq S_7.$$

In 12345255 the two hypotheses force equality. This rules out the two
reflected choices $S_7=\{2,3,4,5,7\}$ and $S_7=\{0,2,3,4,5\}$
under those hypotheses.

The [three conditional reductions](../Erdos699/EightJetSplit27.lean)
separate the remaining work. Their lists contain 34, 32 and 26 tests for
12245256, 12245265 and 12345255 respectively, with some tests shared.
Lean checks that the tests cover all the required positions. Each reduction
still requires a proof of every test in its list. The result above proves
one test for 12345255. All three row vectors remain open.

## 42. Linked positions on rows five and seven

A [degree-83 interpolation](../Erdos699/EightJetLater5272.lean) excludes a
simultaneous gap at position 2 in rows 5 and 7. Reflecting each position
$s$ to $t-s$ in its own row $t$ gives the second restriction. In 5102,
[the two conclusions](../Erdos699/EightJointFifthSeventh.lean) hold at every total.

$$ (2\in S_5\ \lor\ 2\in S_7)\quad\land\quad (3\in S_5\ \lor\ 5\in S_7). $$

If row 5 misses both central positions, row 7 must contain both 2 and 5.
The [same certificate](../Erdos699/EightJetLater5272Price.lean) proves one
entry in each of the lists for 12245265 and 12345255. Along with Section 41
this leaves 34, 31 and 24 entries to prove in the three lists. Some entries
are shared. None of the three row vectors has been excluded completely.

## 43. Exact row products and a normalized Pascal block

The following identities use all grid positions. They impose no upper
bound on the number of strong marks.

For a hypothetical failure at index eight, put
$G_t=\prod_{s=0}^t\gcd(n-t,j-s)$ for $0\le t<8$.
If $n-t=Ad$ with $A$ supported on primes at least eight and
$\gcd(A,d)=1$, then the [exact product](../Erdos699/EightExactRowProduct.lean) is

$$G_t=A\prod_{s=0}^t\gcd(d,j-s).$$

Indeed, each prime power in $A$ must divide some $j-s$ by the carry
condition, and a prime larger than $t$ cannot divide two such terms.
In 5102 let $c=3$ if $j\bmod 3<2$, and $c=1$ otherwise.
Taking $d=2,3,1,6$ on the four free rows gives
[all four values](../Erdos699/EightFreeRowProducts5102.lean).

$$G_3=2(n-3),\qquad G_4=c(n-4),\qquad G_6=n-6,\qquad G_7=24c(n-7).$$

Eliminating $c$ gives $G_7(n-4)=24G_4(n-7)$.

A second description links consecutive rows. For any $i\le j\le n/2$
write $(n)_i$ for the falling factorial, and set

$$M=\gcd\left(\binom nj,(n)_i\right),\quad
L=\binom nj/M,\quad Q_{k,a}=\binom{n-k}{j-a}/L
\quad(0\le a\le k\le i).$$

The [block identities](../Erdos699/EightPascalBlock.lean) prove integrality,
positivity and $Q_{0,0}=M$. For $a\le k<i$,

$$Q_{k,a}=Q_{k+1,a}+Q_{k+1,a+1},\qquad
(n-k)Q_{k+1,a+1}=(j-a)Q_{k,a}.$$

For $a<b\le k<i$ the two-by-two minor satisfies

$$(n-k)(Q_{k+1,a+1}Q_{k+1,b}-Q_{k+1,a}Q_{k+1,b+1})
=(b-a)Q_{k,a}Q_{k,b}.$$

Now specialize to a failure at $i=8$. For any $A\mid n-k$ supported
on primes at least eight, the [complementary gcds](../Erdos699/EightPascalResidues.lean)
satisfy, for $a\le k<8$,

$$\gcd(A,Q_{k,a})\gcd(A,j-a)=A,\qquad
\prod_{a=0}^k\gcd(A,Q_{k,a})=A^k.$$

To see why a prime cannot divide both gcds, suppose $p\mid A$ divides
$j-a$. The recurrence forces $p\mid Q_{k,b}$ for all $b\ne a$ in that
row. If $p$ also divided $Q_{k,a}$, Pascal's rule would give $p\mid M$.
This is impossible since $M\mid8!\gcd(\binom n8,\binom nj)$.

For 5102 we may take $k=6$ and $A=n-6$, so the last product is exactly
$(n-6)^6$. These equations hold even for full support. A contradiction
from the simultaneous equations is still needed.

## 44. A digit test for 5102

Assume $8<j\le n/2$ and $(n\bmod8,n\bmod27,n\bmod125,n\bmod343)=(5,1,0,2)$.
Let $m=(n-3)/2$. For every prime $p\mid m$ take $q_p=p^{v_p(m)}$, and set

$$B=\prod_{p\mid m,\ n\not\equiv q_p+3\pmod{q_p^2}}q_p.$$

If there is a natural number $c$ such that $B\le480c$ and
$c^{9000000}\le n^{6249682}$, then some prime $p\ge8$ divides both
$\binom n8$ and $\binom nj$. The [theorem digit_exclusion](../Erdos699/EightPascalDigitBound.lean)
applies to all such $j$ at once. No strong mark or support count occurs in its hypotheses.

### Reading the four powers from primitive rows

Use the block $Q$ in §43. Let $g_k=\gcd_{a\le k}Q_{k,a}$,
$X_{k,a}=Q_{k,a}/g_k$, $u_k=g_k/g_{k+1}$, and
$C_k=\operatorname{lcm}_{0\le a\le k}\gcd(n-k,j-a)$.
The [primitive recurrence](../Erdos699/EightPascalPrimitive.lean) and
[transfer identities](../Erdos699/EightPascalTransfer.lean) hold for general $i\le j\le n/2$.
For $0\le a\le k<i$ they give

$$C_k u_k=n-k,\quad
u_k X_{k,a}=X_{k+1,a}+X_{k+1,a+1},\quad
C_kX_{k+1,a+1}=(j-a)X_{k,a}.$$

Each entry on row $k+1$ is coprime to $u_k$. Thus
$\gcd(n-k,(j-a)X_{k,a})=C_k$ for [any one column](../Erdos699/EightPascalSignal.lean).
Iteration also gives [determinant identities](../Erdos699/EightPascalVandermonde.lean)
of every order fitting the block.

Suppose the required prime does not exist. For $p=2,3,5,7$ let $t_p=5,1,0,2$
respectively. Write $S_p=p^{v_p(C_{t_p})}$, $S=\prod_p S_p$,
$P_p=p^{v_p(n-t_p)}/S_p$, and $b=1$ if $j\bmod4<2$, otherwise $b=2$.
The [eight successive quotients](../Erdos699/EightPascalLoss5102.lean) are

$$(u_0,\ldots,u_7)=(P_5,bP_3,P_7,1,1,P_2,1,1).$$

The peak bounds imply $p\mid u_{t_p}$. Hence at each prime we can
[independently select any column](../Erdos699/EightPascalSignal5102.lean) $a_p\le t_p$ and recover
$v_p(S_p)=v_p(j-a_p)+v_p(X_{t_p,a_p})$.
For $F=\prod_pP_p$ and $d=\gcd(\binom n8,\binom nj)$, the
[least positive multiplier](../Erdos699/EightPascalCarry5102.lean) $z$ with $F\mid zd$
is $2^{[j\bmod8>5]}7^{[j\bmod7>2]}$. In particular $F\mid14d$.

### Why the third offset gives a test on n alone

For $x=j,n-j$, define $H(x,s)$ as the part supported on primes above seven
of $\gcd(x-s,(n-s)_{8-s})$. Write $R(x,s)=(x-s)/H(x,s)$ and

$$U_a=\prod_{s<a}R(j,s)\prod_{s<8-a}R(n-j,s)\qquad(0\le a\le8).$$

For every cut $a$, a grid point $(s,t-s)$ with $t<8$ satisfies
$s<a$ or $t-s<8-a$. Thus the two initial segments
[cover every large prime power](../Erdos699/EightPascalCover.lean) of $(n)_8$.
Cancellation gives the [exact terminal identities](../Erdos699/EightPascalTerminal.lean)

$$720S\mid bU_a,\qquad bU_a\mid720S X_{8,a},\qquad b\gcd_{0\le a\le8}U_a=720S.$$

Each prime of $m$ exceeds seven. If $n\equiv q_p+3\pmod{q_p^2}$, the
[carry condition at the next digits](../Erdos699/EightLiftDigit.lean) forces $q_p^2$
into one of the shifts on the two sides with $s\le3$. The corresponding
aligned factor removes only $q_p$. Consequently $q_p\mid U_4$.
Since $m$ is coprime to $720S$, [combining the divisors](../Erdos699/EightPascalDigitCut.lean)
gives $m\cdot720S\mid B b U_4$. Now $n\le3m$ and $b\le2$, so
$n\cdot120S\le BU_4$.

The [degree-87 estimate](../Erdos699/EightLiftBudget5102.lean) bounds
$V=\prod_{s=0}^3 (R(j,s)R(n-j,s))^{A_s}$, with $A=(35,26,17,9)$.
We have $U_4^9\mid V$ and $V^{1000000}<n^{2750318}$. It follows that

$$n^{6249682}(120S)^{9000000}<B^{9000000}.$$

Since $S\ge4$, this contradicts the two inequalities on $c$ above.
A separate [joint estimate](../Erdos699/EightLiftPeaks5102.lean) retains
the orders of the two Pascal children at every prime above seven dividing
$\binom n8$, alongside $S_2^{26}S_3^{61}S_5^{70}S_7^{52}$.
The digit test does not force enough prime powers to satisfy the congruence
in every row. The placement and index eight remain open.

## 45. Forced higher digits in 5102

Here $n$ has residues $(5,1,0,2)$ modulo $(8,27,125,343)$, and $8<j\le n/2$.
Suppose there is no common prime as in the target. The conclusions below apply
regardless of how many strong marks there are.

### Which digits have to occur?

Take any prime $p>8$ dividing $\binom n8$. Write $e=\max_{0\le i<8}v_p(n-i)$,
$q=p^e$, $t=n\bmod q$ and $s=j\bmod q$. Then $0\le s\le t<8$. Set

$$X=j-s,\qquad Y=n-j-(t-s),\qquad L=Y-X.$$

All three numbers are divisible by $q$. The [central gap](../Erdos699/EightLiftLine.lean)
makes $L$ positive. The **14 active cells** have $s,t-s<4$ and $|2s-t|\le2$.
At each such prime let $r_p$ be the largest $0\le r\le e$ for which
$p^{e+r}$ divides at least one of $X,Y,L$. At all other cells set $r_p=e$.
The [unweighted product](../Erdos699/EightLiftSupport.lean) satisfies

$$M=\prod_p p^{e-r_p},\qquad M^{11000000}>n^{495842}.$$

For every $p$ contributing to this product and **every** $r_p<k\le e$,
write $n\bmod p^{e+k}=dq+t$ and $j\bmod p^{e+k}=uq+s$.
The [forced split](../Erdos699/EightLiftForced.lean) gives

$$3\le d<p^k,\qquad 0<u<d,\qquad 2u\ne d,\qquad
p^{e+k}\mid d(j-s)-u(n-t).$$

Indeed, the [carry restriction](../Erdos699/EightLiftDirections.lean)
splits the higher block into $u$ and $d-u$. An endpoint would lift one of
$X,Y$, and a midpoint would lift $L$. The determinant follows by eliminating
the common factor $q$ from the two residue formulas. For each shorter block
of length $h\le k$, the [exact direction test](../Erdos699/EightLiftProfile.lean)
for $p^{e+h}\mid a(j-s)-b(n-t)$ is $au\equiv bd\pmod{p^h}$.

### Why the missing product must be large

For a fixed shift $v$ let $L_v=n-2j+v$. Use the weights

$$A=(34,23,13,6),\qquad B'=(32,22,12,5),\qquad
(W_{-2},W_{-1},W_0,W_1,W_2)=(1,5,5,6,1),$$

extended by zero. Define

$$T=\prod_{s=0}^3(j-s)^{A_s}(n-j-s)^{B'_s}
       \prod_{v=-2}^2 L_v^{W_v}\le n^{165}.$$

At $(t,s)$ put $a=A_s$, $b=B'_{t-s}$, $w=W_{2s-t}$,
$c=\min(a,b,w)$ and $H=a+b+w+c$. Precisely the active cells have $c>0$.
The [least extra multiplier](../Erdos699/EightLiftArrears.lean) that makes
$q^H\mid TZ$ hold at all the primes is

$$Z=\prod_p p^{\max(0,eH-v_p(T))}.$$

In particular $Z\mid D=\prod_p p^{c(e-r_p)}$. Each available higher level
adds at least $c$ to the valuation of $T$. This also explains why
$D\le M^6$. The [minimality result for $D$](../Erdos699/EightLiftDeficit.lean)
uses only the least of the three weights, whereas $Z$ uses the full valuation.

The [degree 76 witness](../Erdos699/EightJoint76.lean) supplies a positive integer
$G\le2^{2000013}n^{76}$ divisible by $\gcd(n-t,j-s)^{h_{ts}}$ at all 36 cells.
Its construction uses [interpolation modulo 13](../Erdos699/EightJetJoint76.lean)
and two coprime leading forms. Lean checks the [finite table](../Erdos699/EightLiftTable.lean)
$m_t\le H+h_{ts}$ for $m=(91,77,58,61,46,33,33,28)$. It follows for every
large prime under consideration that $q^{m_t}\mid TZG$. The finite calculation
checks the table and polynomial certificates. The divisibility proof applies
to arbitrary $n,j,p$.

The four small prime powers contribute

$$P=2^{33v_2(n-5)}3^{77v_3(n-1)}5^{91v_5(n)}7^{58v_7(n-2)},
\qquad P^{1000000}\le n^{185750259}.$$

Away from their own peaks the small primes contribute factors
$(1,4,1,2,3,5,1,6)$ in the eight rows. Using $3n\le4(n-t)$, the
[weighted product comparison](../Erdos699/EightLiftSharp.lean) gives

$$n^{427-76}\le8^{427}2^{2000013}P\,TZ.$$

Since $n\ge2^{1100000000}$, the millionth power of the constant is
strictly less than $n^{1820}$. Thus the [joint bound](../Erdos699/EightLiftJoint76.lean) is

$$(TZ)^{1000000}>n^{165247921},\qquad Z^{1000000}>n^{247921}.$$

Using $D\le M^6$ already yields $M^{6000000}>n^{247921}$.
We can sharpen it by [evaluating the polynomial at the other column](../Erdos699/EightLiftMirror.lean).
Keep $j$ in the lower half, replace $s$ by $t-s$ in the interpolation orders,
exchange $A$ and $B'$, and use $W_{-v}$ on $L_v$. The same prime powers occur
because $\gcd(n-t,j-s)=\gcd(n-t,n-j-(t-s))$. The new least weight $c'$
has the same support as $c$, and $c+c'\le11$ in each cell. Its product
$D'=\prod_p p^{c'(e-r_p)}$ satisfies the same lower bound as $D$.
The [paired comparison](../Erdos699/EightLiftPaired.lean) now gives

$$n^{495842}<(DD')^{1000000}\le M^{11000000}.$$

### Two tests that do not require the column

* In §44 the sufficient conditions improve to $B\le2^{119}c$ and
  $c^{9000000}\le n^{6249735}$. The [four shared powers](../Erdos699/EightPascalJointPeaks.lean)
  still contribute $S_2^8 S_3^{43} S_5^{52} S_7^{34}$ after removing $U_4^9$
  from $V$. The [tighter estimate](../Erdos699/EightPascalTightBudget.lean)
  gives $(2^{874}V)^{1000000}<n^{2750265}$, and the
  [small prime factors](../Erdos699/EightPascalBaseUnits.lean) give the stated constant.
* For each $p$ above, take the largest $1\le k\le e$ for which
  $n\bmod p^{e+k}$ equals $q+t$ or $2q+t$. Set $k=0$ if there is none.
  Form $R=\prod_p p^{b_t(e-k)}$ with $b=(5,6,5,6,5,6,5,0)$.
  A split of one or two is always an endpoint or a midpoint.
  Consequently [the row product](../Erdos699/EightLiftRows.lean) is a multiple
  of $D$, and $R^{1000000}\le n^{247921}$ suffices to exclude the whole row.

There are also [simultaneous bounds for parallel lines](../Erdos699/EightLiftParallel.lean).
For $d=3$ the two interior splits have slopes $1/3$ and $2/3$.
On $(s,t-s)=(0,0),(1,2),(2,1),(3,3)$ they use just
[four lines](../Erdos699/EightLiftThirdLines.lean). If $\mathcal P$ is a set of
such primes with block lengths $k_p$ as in
[thirdAllowed](../Erdos699/EightLiftThirdBundle.lean), put $Q=\prod_{\mathcal P}p^e$,
$J=\prod_{\mathcal P}p^{k_p}$ and $S_* = S_2^8 S_3^{43} S_5^{52} S_7^{34}$.
The [combined estimate](../Erdos699/EightLiftThirdBound.lean) gives
$(360S Q^2J)^{9000000}(2^{856} S_*)^{1000000}< n^{38750265}$.

A complete exclusion still needs to prevent enough noncentral splits from
occurring simultaneously. The two row tests are sufficient conditions.
Neither has been proved to hold on every candidate row.

## 46. Two directions at a strong mark in 5102

Assume a failure as in §45 and keep its notation $p,e,q,t,s$. Choose
**two** pairs $(d,u)$ in each cell, independently of the choices in all
other cells. Allow $1\le d\le1024$ and $0\le u\le1024$. Let $r$ be the
largest $1\le r\le e$ for which either pair satisfies

$$p\nmid d,\qquad p^{e+r}\mid d(j-s)-u(n-t).$$

Set $r=0$ if there is no such level. Define

$$M_{ts}=\prod_{p\text{ in }(t,s)}p^{e-r},\qquad
m=(6,4,3,9,6,2,4,4),\qquad b_t=\lfloor m_t/3\rfloor,\qquad
Z=\prod_{t=0}^7\prod_{s=0}^t M_{ts}^{b_t}.$$

The [global inequality](../Erdos699/EightTangentCompare.lean) is
$Z^{1000000}>n^{89841}$. There is a [fixed strong mark](../Erdos699/EightTangentStrong.lean)
$(t,s)$ with $t\ne5$ for which **every** choice of the two pairs satisfies

$$M_{ts}^{44000000}>n^{89841},\qquad M_{ts}^{1000000}>n^{2041}.$$

Indeed, if each cell with $b_t>0$ admitted two directions violating
the first inequality, one could [choose them simultaneously](../Erdos699/EightTangentSelect.lean).
The identity $\sum_t(t+1)b_t=44$ would contradict the global inequality.
The [prime power divisibilities](../Erdos699/EightTangentCellGcd.lean)
give $M_{ts}\mid\gcd(n-t,j-s)$. The product of the full $q$ over primes
that fail to reach $r=e$ is also a multiple of $M_{ts}$.

### Why two directions fit

Write $A=n-t$, $B=j-s$ and $D=dB-uA$. For the degree-$k$ part of the
translated polynomial write $P_k(A,B)=\sum_{i=0}^k c_i A^{k-i}B^i$. Then

$$d^kP_k(A,B)=\sum_{z=0}^k T_z A^{k-z}D^z,\qquad
T_z=\sum_{i=z}^k c_i\binom iz d^{k-i}u^{i-z}.$$

For $k<m_t$ set either all $k+1$ coefficients to zero or the first
$m_t-k$ values of $T_z$ for each of the two directions, whichever takes
fewer equations. This [system](../Erdos699/EightTangentBoxDefs.lean)
has 397 listed equations on 406 coefficients of total degree at most 27.
Charging [each equation separately](../Erdos699/EightTangentBoxHeight.lean)
costs $34538<9\cdot3848$ extra bits. The [pigeonhole argument](../Erdos699/EightTangentBoxLinear.lean)
produces a nonzero integral polynomial with coefficients of absolute value
at most $2^{3848}$. The [nonvanishing theorem](../Erdos699/EightTangentValues.lean)
gives $0<|F(n,j)|\le 2^{3900}n^{27}$.

All layers $k<m_t-b_t$ vanish. In higher layers with $k<m_t$, each
surviving term has $z\ge m_t-k$, so its order at $p$ is at least
$ek+rz\ge em_t-(e-r)b_t$. Since $p\nmid d$, the [local divisibility](../Erdos699/EightTangentLocal.lean)
is $q^{m_t}\mid |F(n,j)|p^{(e-r)b_t}$. At $r=0$ the vanishing layers
alone suffice.

For $Q_p=\max_{0\le i<8}p^{v_p(n-i)}$ the [product comparison](../Erdos699/EightTangentPrice.lean)
gives

$$n^{11}\le840^{38}2^{3900} Z Q_2^2 Q_3^4 Q_5^6 Q_7^3.$$

On the millionth-power scale, the four [peak inequalities](../Erdos699/EightTangentPriceStrong.lean)
with multipliers $53,27,61,1305$ bound the weighted sum of lower levels
by $10910101$. Allowing 15 for rounding and 42 for the numerical constant,
$Z^{1000000}\le n^{89841}$ would give
$11000000\le10910101+15+42+89841=10999999$.

### A test using only the row digits

Let $k_p$ be the largest $0\le k\le e$ with
$\lfloor(n\bmod p^{e+k})/q\rfloor\le1024$. When $k_p>0$, this block
$d$ is prime to $p$ by maximality of $e$. A [carry-free split](../Erdos699/EightTangentDigit.lean)
supplies $0\le u\le d$ reaching at least $k_p$ levels. For each offset $t$
select up to two primes. Put $c_p=k_p$ for selected primes and $c_p=0$
otherwise. The [row test](../Erdos699/EightTangentTwo.lean) excludes
every allowed $j$ in the row $n$ if

$$\left(\prod_p p^{(e-c_p)b_t}\right)^{1000000}\le n^{89841}.$$

At the fixed strong mark, selecting any two primes within the cell still
leaves $\left(\prod_{p\text{ in }(t,s)}p^{e-c_p}\right)^{44000000}>n^{89841}$.
The carry restriction does not yet give a sufficiently small remaining
product for all $n$. In particular, the argument allows large high blocks
and more than two different directions at a single mark.

## 47. Reduced slopes in the fourteen active cells

Suppose 5102 fails at $(n,j)$ and take $p,e,q,t,s$ as in §45. Read the
next $e$ digits of the two numbers, so

$$n\bmod q^2=d_p q+t,\qquad j\bmod q^2=u_p q+s.$$

Maximality of $e$ gives $p\nmid d_p$. The absence of a carry gives
$0\le u_p\le d_p$. Write the reduced fraction $u_p/d_p$ as $b_p/a_p$,
including $0/1$ when $u_p=0$. These are the [reduced slopes](../Erdos699/EightFocusReduce.lean).

**There is a strong mark among the fourteen active cells of §45 at which
either a denominator exceeds $2^{40}$ or at least three distinct reduced
slopes occur.** The alternatives can overlap. Thus the [exclusion theorem](../Erdos699/EightFocusSlopes.lean)
applies whenever every active strong mark has at most two slopes, each of
denominator at most $2^{40}$. There is no bound on the number of primes
sharing a slope. This mark and the one from §46 may differ.

More precisely, fix that mark and choose any two fractions with positive
denominators and nonnegative numerators, all at most $2^{40}$. Remove
every prime having either reduced pair. The product $R$ of the full
powers $q$ of the remaining primes satisfies

$$R^{21000000}>n^{76715}.$$

This follows from a stronger [order estimate](../Erdos699/EightFocusSelect.lean)
that also credits partial lifts. Use the definition of $M_{ts}$ from §46
with the new direction bound. The same mark works for **every** pair of
directions and satisfies $M_{ts}^{21000000}>n^{76715}$. In particular,
$M_{ts}^{1000000}>n^{3653}$. For a prime with reduced pair $(a_p,b_p)$,
the equality $a_p u_p=b_p d_p$ gives $q^2\mid a_p(j-s)-b_p(n-t)$ and
$p\nmid a_p$. Such a prime contributes 1 to $M_{ts}$ if its direction
was chosen. This proves $M_{ts}\mid R$.

### Concentrating the missing factors

Set $w=(19,15,11,13,11,5,7,6)$ and $A=(6,4,2,0,0,0,0,0)$.
At each cell prescribe $h_{ts}=\max(0,w_t-A_s-A_{t-s})$. Use
$c_{ts}=\lfloor h_{ts}/3\rfloor$ on the fourteen cells and zero elsewhere.
The [weights](../Erdos699/EightFocusDefs.lean) sum to 21. Their positive
entries, displayed with row coordinate $s$ and column coordinate $t-s$, are

| $s$ \ $t-s$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 2 | 1 | 1 | 0 |
| 1 | 1 | 1 | 2 | 2 |
| 2 | 1 | 2 | 2 | 1 |
| 3 | 0 | 2 | 1 | 2 |

In the translated polynomial of §46 set all coefficients below degree
$h_{ts}-c_{ts}$ to zero. For $h_{ts}-c_{ts}\le k<h_{ts}$ impose the two
directional conditions through order $h_{ts}-k-1$. The [interpolation system](../Erdos699/EightFocusBox.lean)
uses 396 equations and $38303<10\cdot3848$ extra bits for directions
up to $2^{40}$. Its nonzero solution again has degree at most 27 and
coefficients bounded by $2^{3848}$ in absolute value.

Put $Z_*=\prod_{t,s} M_{ts}^{c_{ts}}$. The [local estimate](../Erdos699/EightFocusOrder.lean)
gives $q^{h_{ts}}\mid |F(n,j)|Z_*$. Multiply by the [column product](../Erdos699/EightFocusSides.lean)

$$S=\prod_{i=0}^7 (j-i)^{A_i}(n-j-i)^{A_i}\le n^{24}.$$

Since $q$ divides both $j-s$ and $n-j-(t-s)$, this supplies the rest of
$w_t$. The sum of the eight orders is 87, leaving $87-27-24=36$ powers of
$n$ in the comparison with the four peaks. The [four-peak estimate](../Erdos699/EightFocusPrice.lean)
combines four upper bounds with multipliers $46,15,375,37$. Their sum
bounds 927 times the price with weights $(5,15,19,11)$. The integer
price is at most $35923187$. Since
$35923187+50+47+76715=35999999$, the [global comparison](../Erdos699/EightFocusGlobal.lean)
forces $Z_*^{1000000}>n^{76715}$. Independent choice of the two directions
at each active cell now gives the fixed mark, as in §46.

The argument still allows a large reduced denominator or three slopes
at that mark. The count of fourteen locates a necessary obstruction.
It does not count the remaining layouts.

## 48. Three directions at one mark in 5102

Use the same reduced slopes as in §47. There is a [second necessary condition](../Erdos699/EightTrioSlopes.lean)
for any failure in 5102. Among the following 21 cells at least one strong
mark has a reduced denominator greater than $2^{40}$ or at least **four**
different reduced slopes.

| Offset $t$ | Eligible $s$ |
|---|---|
| $0,1,3,4$ | All $0\le s\le t$ |
| $6$ | $1,2,3,4,5$ |
| $7$ | $2,3,4,5$ |

At this mark, deleting all primes belonging to any three bounded reduced
directions leaves a product $R$ of full prime powers with
$R^{24000000}>n^{117613}$. The mark may differ from the one in §47.
In particular, one cannot combine the two results to claim four slopes
within the fourteen active cells.

### Proof

For each cell choose three directions of height at most $2^{40}$.
Write $N_{ts}=\prod p^{e-r}$ for its remaining product after giving each
prime the largest extra order obtained by any one of the three choices,
as in §46. Use [row weights](../Erdos699/EightTrioDefs.lean)
$w=(26,20,15,18,14,7,10,8)$ and column weights $A=(9,6,4,2,0,0,0,0)$.
Set $h_{ts}=\max(0,w_t-A_s-A_{t-s})$, $c_{ts}=\lfloor h_{ts}/4\rfloor$.
The positive entries of $c$ have exactly the support in the table,
and $\sum_{t,s}c_{ts}=24$.

Set every coefficient to zero in the layers below $h_{ts}-c_{ts}$.
In each remaining layer $k<h_{ts}$ use $h_{ts}-k$ equations per direction.
The [394 equations](../Erdos699/EightTrioBox.lean) require 43670 extra
bits, below $12\cdot3848$. This retains the same degree and coefficient
bounds as in §47. Let $Z_3=\prod_{t,s}N_{ts}^{c_{ts}}$.
The [local factors](../Erdos699/EightTrioOrder.lean) supply
$q^{h_{ts}}\mid |F(n,j)|Z_3$. The [two column products](../Erdos699/EightTrioSides.lean)
cost 42 powers of $n$. Since the row weights sum to 118, this leaves
$118-42-27=49$ powers against the four peaks.

Combining three [peak bounds](../Erdos699/EightTrioPrice.lean) gives
$2(9,25,33,19)+(10,26,33,20)+(7,24,31,17)=5(7,20,26,15)$.
The price is at most $48882268$. The allowances for rounding and constants
are 68 and 50, so the [weighted inequality](../Erdos699/EightTrioGlobal.lean)
is $Z_3^{1000000}>n^{117613}$. By [independent selection](../Erdos699/EightTrioSelect.lean),
the same cell satisfies $N_{ts}^{24000000}>n^{117613}$ for every triple.
There $N_{ts}^{1000000}>n^{4900}$. Each selected reduced direction removes
all the corresponding prime powers, giving $N_{ts}\mid R$.

Both this test and §47 apply independently of the number of strong marks.
A complete argument must still rule out the simultaneous occurrence of
the two necessary conditions.


## 49. Two distinct marks and a conditional prime count

For 5102 the proof now forces **two distinct strong marks** at which
every pair of directions of height at most $2^{40}$ leaves a large product.
One lies in the fourteen cells of §47. The other lies in the following
[twelve cells](../Erdos699/EightOuterDefs.lean), all outside the first set.

| Offset $t$ | Eligible $s$ |
|---|---|
| $3$ | $0,3$ |
| $4$ | $0,4$ |
| $6$ | $1,2,4,5$ |
| $7$ | $2,3,4,5$ |

The [two bounds](../Erdos699/EightOuterSelect.lean) are
$M_{ts}^{21000000}>n^{76715}$ at the first mark and
$M_{ab}^{20000000}>n^{124653}$ at the second, with $M$ as in §47.

### Counting the primes

Suppose no strong mark in the union of these 26 cells has a reduced
denominator above $2^{40}$. Each of the two marks then requires at least
three slopes. The 21 cells from §48 are contained in the same union.
One of them must have at least four slopes. Even if this is one of
the first two marks, there are two different labels with at least
four and three primes respectively.

Every strong mark has a prime in its cell, since the two residues modulo
$p$ at that mark agree with the residues modulo its full power $q$.
The [counting argument](../Erdos699/EightOuterCount.lean) uses the
27 strong marks guaranteed by [the earlier result](../Erdos699/EightTwentySeven5102.lean).
Removing the primes in the two labels loses at most two marks. This leaves
at least $27-2+4+3=32$ different primes greater than eight in $\binom n8$.

Adding the four small primes yields the following [alternative](../Erdos699/EightOuterAlternative.lean).
For any failure at 5102, at least one of the following holds.

* A strong mark in the indicated 26 cells has a reduced denominator above $2^{40}$.
* At least 36 distinct primes divide $\binom n8$. Under the same denominator
  bound this count still holds after dividing by $\gcd(\binom n8,210^K)$
  for every $0\le K\le92899998$.

The unconditional lower bound of 31 remains in force. Neither a large
denominator nor a count of 36 primes has been ruled out.

### How to force the second mark

The new row weights are $(29,24,19,22,17,10,12,11)$ and the column
weights are $(11,9,6,3,0,0,0,0)$. Form $h_{ts}$ as in §47. Set
$c_{ts}=0$ on the fourteen active cells, and $c_{ts}=\lfloor h_{ts}/3\rfloor$
elsewhere. Its support is the twelve cells above and its sum is 20.
All the missing factors therefore come from outside the first region.

The [general two-direction interpolation lemma](../Erdos699/EightOuterBox.lean)
accepts a table of orders and a table of losses satisfying its size
and multiplicity conditions. Here it uses 395 equations, and the extra
cost is $39077<11\cdot3848$ bits. The [column factors](../Erdos699/EightOuterOrder.lean)
cost 58 powers of $n$, leaving $144-58-27=59$ for the comparison.
The [peak weights](../Erdos699/EightOuterPrice.lean) satisfy

$$4(10,24,29,19)=2(1,1,1,1)+(33,77,91,58)+(5,17,23,16).$$

The corresponding level bound $58831961$, together with allowances
82 and 53, gives the [product estimate](../Erdos699/EightOuterGlobal.lean)
$\left(\prod_{t,s}M_{ts}^{c_{ts}}\right)^{1000000}>n^{124653}$.
Choosing directions independently yields the second fixed mark.

## 50. A row test using the second block of one or two prime powers

The count in §49 can be used even when the reduced denominators are
unknown. For a prime $p>8$ dividing $\binom n8$, write
$q=\max_{0\le t<8}p^{v_p(n-t)}$ and $d=\lfloor(n\bmod q^2)/q\rfloor$.
Say that $p$ [passes the row test](../Erdos699/EightSparseAlternative.lean)
if all three inequalities hold.

$$q^{1000000}>n^{1633},\qquad 2^{40}<d<q,\qquad 2^{40}q<n.$$

Write $C$ for the number of distinct prime factors of $\binom n8$.
For any failure in 5102, the following conditions hold simultaneously.

| Condition on the row | Necessary number of distinct primes passing the test |
|---|---:|
| $C<36$ | At least one |
| $C<33$ | At least two |

Neither test uses $j$. If a row fails either requirement, every allowed
column has the common prime in the original conjecture.

### Why a single large factor is necessary

Consider a cell that satisfies the two-direction bound of §47 and
contains at most two primes. Delete all slopes with reduced denominator
at most $2^{40}$.
There are at most two such directions. The remaining product $R$
satisfies $R^{21000000}>n^{76715}$. If every remaining prime power
satisfied $q^{1000000}\le n^{1633}$, the exponents would give
$76715<1633\cdot 2\cdot 21$, which is false. The corresponding argument
for the three-direction bound in a cell with at most three primes uses
$1633\cdot 3\cdot 24=117576<117613$.
The [formal proof](../Erdos699/EightSparseDirections.lean) picks successive
directions and uses the same estimates after each deletion.

Consequently the **same** prime has both a large power $q$ and a
reduced denominator greater than $2^{40}$. Since the denominator is
at most $d$, the [row inequalities](../Erdos699/EightSparseRow.lean)
follow from $dq\le n\bmod q^2\le n$.

### Counting without a denominator assumption

Let $m$ be the number of strong marks. If two different cells contain
$x$ and $y$ primes, the [label count](../Erdos699/EightSparseCount.lean)
gives $C\ge m+x+y+2$. A mark satisfying the three-direction bound and
a different one satisfying the two-direction bound exist by §49.
If $C<m+9$, their sizes cannot both be at least four and three respectively.
This gives one qualifying prime. If $C<m+6$, the two distinct marks
satisfying the two-direction bound each contain at least one and at most
two primes. They give two different qualifying primes. Now use $m\ge27$.

These arguments allow rows with enough qualifying primes, and they do
not impose an upper bound on $C$. Placement 5102 remains open.

## 51. Seven strong marks by varying the interpolation conditions

At least **seven distinct strong marks** in a 5102 failure satisfy the
following bound. At each of them, every pair of directions with coordinates
at most $2^{40}$ and positive first coordinate leaves

$$M_{ts}^{37000000}>n^{76715}.$$

Here $M_{ts}$ counts the missing powers after partial lifts as in §46.
The [set of marks](../Erdos699/EightAdaptSeven.lean) is fixed before
choosing the two directions. This result uses a different product threshold
from §§47 and 49.

### Why six exceptions are allowed

Use $h_{ts}$ and the two column factors of §47. For an arbitrary set $S$
of cells, set $c_{ts}=0$ on $S$ and $c_{ts}=\lfloor h_{ts}/3\rfloor$
everywhere else. Thus each cell in $S$ receives full ordinary vanishing,
independent of its higher digits. With $S$ empty the sum of the loss
weights is 37. The [interpolation cost](../Erdos699/EightAdaptBudget.lean)
is $354\cdot3848+41997=1404189$, leaving $158099$ below the limit
$406\cdot3848$. Restoring full vanishing at any single cell increases
the cost by at most 26201. Even six such increases leave 893 to spare.

Whenever the total increase is less than 158099, the same
[four-peak comparison](../Erdos699/EightAdaptGlobal.lean) gives
$(\prod M_{ts}^{c_{ts}})^{1000000}>n^{76715}$. Choosing the two directions
independently [forces a strong mark outside $S$](../Erdos699/EightAdaptSelect.lean)
that satisfies the displayed bound for every pair. Apply this with $S$
equal to the whole set of such strong marks with positive initial weight.
Their combined cost increase must be at least 158099. Since
$6\cdot26201<158099$, there are at least seven of them.

### Two counts that use only the row

Keep $p,q,d$ and $C$ from §50. Let $N_k$ count the primes $p>8$ dividing
$\binom n8$ with $d>2^{40}$ and $q^{1000000}>n^k$. All counts are of
distinct primes. A prime counted by $N_{2073}$ is also counted by $N_{1036}$.
The [row inequalities](../Erdos699/EightAdaptRow.lean) are

$$C+N_{1036}+N_{2073}\ge45,\qquad
N_{1036}=0\ \Longrightarrow\ C\ge46,\qquad
C=31\ \Longrightarrow\ N_{2073}\ge7.$$

In particular, if a row violates any of these requirements then every
allowed column has the common prime in the original question.

To see how the counts arise, let $m$ denote the number of strong marks
and $r$ the number selected by the new test. In a selected cell with one
prime, [the product bound](../Erdos699/EightAdaptFactor.lean) forces that
prime to count towards $N_{2073}$. With two primes it forces at least one
to count towards $N_{1036}$. Indeed, $2073\cdot37$ and $1036\cdot2\cdot37$
are both at most $76715$. A prime has just one cell label, so this
accounting cannot charge either count twice for the same prime.
The [label estimate](../Erdos699/EightAdaptCount.lean) therefore gives
$C+N_{1036}+N_{2073}\ge m+2r+4$. Here $m\ge27$ and $r\ge7$.

When $C=31$, every selected cell must contain exactly one prime.
When $N_{1036}=0$, every selected cell must contain at least three,
and the three-direction cell of §48 must contain at least four by §50.
This last cell adds at least one more prime even if it is already selected.

The estimates leave open the possibility of many distinct prime factors
or many large second blocks in a single row. They apply to all layouts
without excluding all of them.

## 52. A simultaneous congruence for the second blocks at offset three

The second blocks cannot be chosen independently, even when all of
them exceed the direction bound in §51. Suppose 5102 fails, put
$m=(n-3)/2$, and write $r=\omega(m)$ and $C=\omega(\binom n8)$, where
$\omega$ counts distinct prime factors. For each $p\mid m$, let
$q_p=p^{v_p(m)}$ and

$$d_p=\left\lfloor\frac{n\bmod q_p^2}{q_p}\right\rfloor
     =\left(2\frac{m}{q_p}\right)\bmod q_p.$$

All these primes exceed eight. The [block formula](../Erdos699/EightBlockDigits.lean)
uses $n=2m+3$ and $q_p>3$. Each $d_p$ is positive, since $p$ divides
neither $2$ nor $m/q_p$. The [central gap](../Erdos699/EightLiftLine.lean)
gives $8<j<m$. If $m$ were a prime power, then $n\bmod m=3$ while
$j\bmod m=j>8$. That prime would divide both binomial coefficients.
In particular $r\ge2$.

### A restriction for arbitrary second blocks

Let $D$ be **any positive common multiple** of the $d_p$, and set
$w_p=D/d_p$. The [joint congruence](../Erdos699/EightBlockSum.lean)
and [strict lower bound](../Erdos699/EightBlockJoint.lean) give

$$T=\sum_{p\mid m}2w_p\frac m{q_p},\qquad T\equiv D\pmod m,\qquad T>D.$$

Indeed, modulo $q_p$ the summand for $p$ is congruent to $w_pd_p=D$,
and every other summand vanishes. The full prime powers are pairwise
coprime and their product is $m$. Also, each summand is at least $D$.

Thus $T\ge m+D$. If $q_p>2r w_p$ for every $p$, the
[upper bound](../Erdos699/EightBlockSize.lean) would give $T<m$.
Consequently, for some $p\mid m$,

$$q_p d_p\le 2r D.$$

One may take $D$ to be the least common multiple. This test involves
the row index alone and has no fixed upper cutoff on the digits.

### When the blocks are all equal

If every $d_p$ is the same, all $w_p$ can be taken equal to one.
Then $r\ge12$. In fact, for at most eleven primes, the
[reciprocal bound](../Erdos699/EightBlockHarmonic.lean) gives
$1000T\le(11\cdot43+502)m=975m$. Each prime at least 47 contributes
at most $43m$ on this scale. For the ten primes strictly between
8 and 47, the sum of the extra charges $\lceil2000/p\rceil-43$ is 502.
The proof covers arbitrarily large primes and all their exponents.

All $r$ primes have a label among the four cells at offset three.
The [count at that offset](../Erdos699/EightBlockConstant.lean) gives
$C\ge27+r$. The other cells account for at least $27-4$ strong marks,
and the four small primes are separate. Thus equal blocks require
**both $r\ge12$ and $C\ge39$**, whatever their common value.

The general congruence still permits unequal blocks with a large least
common multiple. The argument also leaves the equal-block case above
these two thresholds open.

## 53. The Nekocafe theorem

Take $r\ge2$ pairwise coprime bases $q_i>1$, let $M=\prod_i q_i$
and take a positive integer $A$ coprime to $M$. Write $Q=\min_i q_i$.
The second digit of $AM$ from the right in base $q_i$ is the positive
residue $d_i=A(M/q_i)\bmod q_i$. Put $U=\{d_i\}$, $k=|U|$ and
$H=\max U$. For $D=\prod_{u\in U}u$, the [Nekocafe theorem](../Erdos699/Nekocafe.lean)
gives

$$
\gcd(A,D) Q < A\sum_i D/d_i
  \le Ar H^{\underline{k-1}}\le Ar H^{k-1}.
$$

Here $H^{\underline j}$ denotes the product of the $j$ largest positive
integers at most $H$, with empty product one. The strict inequality
works for **any** positive common multiple $D$ of the digits.
Indeed $T=\sum_i (D/d_i) A(M/q_i)$ equals $D$ modulo every $q_i$.
Also $T\ge rD>D$. Thus $T-D$ is a positive multiple of $M$ and of
$g=\gcd(A,D)$. Since $g$ is coprime to $M$, we have
$gM<T$ and $QT\le AM\sum_i D/d_i$. For the displayed choice of $D$,
each weight is a product of $k-1$ distinct positive digits.
For a common residue, compare [Lagarias, Lemma 2.1](https://arxiv.org/pdf/0712.3954#page=6).
The name here is a project convention.

For $A=2$ and three bases, $Q<6H^2$ has best possible leading
constant. For $s$ a positive multiple of 60 the [quartic construction](../Erdos699/NekoSharp.lean)
has $6-19/s<Q/H^2<6$. The same proof works on
$s\equiv3180654\pmod{4630500}$. There $n=2M+3$ reduces to
$5303125$ modulo $9261000$. These are pairwise coprime bases,
with no primality requirement. In the [application to 5102](../Erdos699/EightNekocafe.lean)
the bases must be the full prime powers of $(n-3)/2$.
Neither the row congruence nor the sharp family supplies a counterexample.
