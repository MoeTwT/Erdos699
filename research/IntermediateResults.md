# Intermediate results that transfer to the remaining columns

The [original question](../Erdos699/Target.lean) is open. Write $G_i=\gcd(\binom ni,\binom nj)$. A failure at $i$ means $1\le i<j\le n/2$ and no prime at least $i$ divides $G_i$.

The [earlier guide](SolvedColumns.md) groups the methods by their role in a proof. Here the starting point is a specific intermediate statement, with the hypotheses needed to use it again.

| Old result | Additional deduction | Scope |
|---|---|---|
| [Normalized cubic discriminant](../Erdos699/CubicHessianFloor.lean) | [A joint test for an odd divisor of the row and a power of two in the column](../Erdos699/CubicMixedPart.lean) | 3 |
| [Small primes in the row](../Erdos699/RowPowers.lean) and [divisibility at a shifted position](../Erdos699/RowSlope.lean) | [Cubic bounds for rational approximations and two whole-row tests](../Erdos699/ShiftedSlope.lean) | 4, 5 |
| [Pair inequalities in earlier placement proofs](../Erdos699/ProjectedPowers.lean) and [the index factor](../Erdos699/PeakDivisor.lean) | [A stronger lower bound on the second index](../Erdos699/SixProjectedEdge.lean) | 6, large rows |
| [Twelve large primes](../Erdos699/EightTwelveFactors.lean) and [the last position](../Erdos699/EightLastPrimes.lean) | [Simultaneous divisibility across mixed products](../Erdos699/MixedFactors.lean) | 8 |
| [The three differences defining a cell](../Erdos699/EightAbsProfile.lean) and [the upper side of its frame](../Erdos699/WindowFloor.lean) | [342 possible cells](../Erdos699/ProjectedCells.lean) and [at most 4,211 exceptional rows](../Erdos699/ProjectedCount.lean) | All failures with $i\ge7$ combined |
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
| [New projections and translated levels](../Erdos699/ProjectedCount.lean) | 342 | **4,211** |

As a numerical cross-check, removing the twelve cells from the old sum leaves 4,296. Updating the lower bounds gives 4,290, and using the translated ceilings gives 4,211.

The finite addition in `total_cost` sums proved bounds on the sizes of the cells. In `count_ge_seven` the input is an arbitrary finite set of distinct rows, each with any failing pair $7\le i<j\le n/2$. A collection of more than 4,211 distinct exceptional rows would contain a finite subset of size 4,212. No bound on the row numbers was used. The argument neither identifies the largest possible row nor deletes a new residue class.

## 6. Revisiting the interpolation tests for 2015, 5102 and 1025

A [cut used for 1602](../Erdos699/EightEarlySides1602Pairs.lean) says that the upper level at 3 is at most 706,579 or the one at 5 is at most 713,858. Shortening the window can only decrease each upper level. Passing to the lower levels subtracts one. This argument applies to each of the 143 cuts at every width up to 14. For a failure at eight, [`cut35_of_failure`](../Erdos699/ProjectedPowers.lean) gives

$$
x_3\le706578\quad\text{or}\quad x_5\le713857.
$$

The [original interpolation profile](jet_cover/README.md) $(720000,710000,720000,720000)$ violates this disjunction. It satisfies the weaker sum bound $x_3+x_5\le1490125$. Keeping the two alternatives is essential.

Keep the prime order $2,3,5,7$. The following are the [degree ceilings on a selected factor](../Erdos699/JetBoundary.lean) at two replacement profiles. The proof uses a different set of point weights for each entry, except for 2015 and 1025 in the first row, which share a set.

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
