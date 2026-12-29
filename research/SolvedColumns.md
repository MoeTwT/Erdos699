# Reusing the proofs of the solved columns

The [original question](../Erdos699/Target.lean) is open. The [reduction](../Erdos699/Reduction.lean) leaves $i=3,4,5,6,8$. A failure below always means $1\le i<j\le n/2$ and that no prime $p\ge i$ divides $G=\gcd(\binom ni,\binom nj)$.

The [first four arguments](TransferMethods.md) were a selection. This inventory starts from each solved range, identifies the mathematical step behind the certificates and follows it to a reusable statement. A row of the inventory groups related results by what they prove. It makes no claim about historical priority. The Lean files retain the credits for earlier work.

The [review of intermediate results](IntermediateResults.md) follows specific lemmas into all five remaining columns. It lowers the combined bound at and above seven to [4,211 rows](../Erdos699/ProjectedCount.lean).

## Where the solved cases enter

| Smaller index | Entry point | What survives a change of index |
|---|---|---|
| 1 and 2 | [Small](../Erdos699/Small.lean) | An integer divisibility relation followed by a size comparison |
| 7 | [Only 021](../Erdos699/SevenReduction.lean) and [its exclusion](../Erdos699/SevenOrder021.lean) | The unconditional estimates on small prime powers and the interpolation machinery |
| 9 | [Positions](../Erdos699/NineLocations.lean) and [0312](../Erdos699/NineCase0312.lean) | Capacity, determinant inequalities and elimination of capped sums |
| 10 | [TenColumn](../Erdos699/TenColumn.lean) | A two-prime bound with variable width and a position-dependent estimate |
| 11, 13, 16–25 | [AsymColumns](../Erdos699/AsymColumns.lean) | Asymmetric Padé estimates and a comparison retaining the leading constants |
| 12 and 15 | [SlotColumns](../Erdos699/SlotColumns.lean) | A collision or a prime power in the rising part of a product |
| 14 | [FourteenClosure](../Erdos699/FourteenClosure.lean) | Weighted prefix bounds and a tree for combining pair bounds |
| 26 and 32 | [SharpColumns](../Erdos699/SharpColumns.lean) | An extracted common divisor at consecutive degrees. This also gives a second proof at 23 |
| 27, 30 and 33 | [PadeColumns](../Erdos699/PadeColumns.lean) | A saving of one third in the exponent of the product of peak powers |
| 28, 31 and 34 | [Critical](../Erdos699/Critical.lean) | A separation theorem when the exponents on both sides agree |
| 29 | [Column29](../Erdos699/Column29.lean) | A second prime covering all the indices missed by the first in a short interval |
| Every index from 35 on | [OmaThirtyFive](../Erdos699/OmaThirtyFive.lean) | Carry counts, bounds on the number of primes and prime windows in complementary ranges |

## Eighteen reusable steps in the earlier proofs

The numbering is for lookup. A use at a different index still has to meet the hypotheses in the linked source.

| No. | Mathematical operation | Lean source and scope |
|---|---|---|
| 1 | Transfer a denominator through the gcd | [choose_dvd_gcd_mul](../Erdos699/LeeBasic.lean) gives $\binom ni\mid G\binom ji$. [Small](../Erdos699/Small.lean) only needs the ratio to exceed one. |
| 2 | Count the available small primes | [le_pow_card_of_dvd_choose](../Erdos699/LeeBasic.lean) bounds a divisor by $n$ to the number of its prime divisors. This gives a growth restriction even without knowing the peak positions. |
| 3 | Count carry levels separately for each prime | [factorial_gain](../Erdos699/OmaThirtyFive.lean) and [clipped_factorial_gain](../Erdos699/ClippedGain.lean) stop charging a prime above the last possible carry. The latter occurs in the asymmetric, slot and Padé comparisons. |
| 4 | Cover a range of second indices using residues | [Column29](../Erdos699/Column29.lean) covers the interval left by the first prime with a second. [chain_window](../Erdos699/OmaThirtyFive.lean) treats chains of intervals. The early range needs its endpoints checked. |
| 5 | Retain the location of a maximum | [positions](../Erdos699/SlotPeak.lean) separates collisions from distinct positions. [SlotBulk](../Erdos699/SlotBulk.lean) uses the latter to recover a factor. |
| 6 | Bound several peaks in one slot | [collision_low](../Erdos699/NineJointCapacity.lean) works for any width and finite set of primes. The sum of their lower levels is strictly below the scale. |
| 7 | Bound a weighted sum using ordered prefixes | [box_sound](../Erdos699/FourteenBox.lean) combines individual bounds with the number of occupied slots. Its six-peak counting argument depends on the number of primes. |
| 8 | Branch on which of two levels is small | [check_sound](../Erdos699/FourteenTree.lean) requires every branch to close. [EightTriple](../Erdos699/EightTriple.lean) uses the same tree and tightening operations for three-coordinate bounds. |
| 9 | Separate nearby multiples of prime powers | [exclusive](../Erdos699/PowerSieve.lean) works for unbounded exponents by checking refinements of arithmetic progressions. The six bases, distance 33 and small cofactors are important. |
| 10 | Extract a common divisor from Padé coefficients | [form_dvd](../Erdos699/PadeDivisor.lean) works at degrees $4r,4r+1$. [SharpBound](../Erdos699/SharpBound.lean) uses the saving at both degrees. |
| 11 | Vary the degrees asymmetrically | [AsymTail](../Erdos699/AsymTail.lean) supplies pair estimates reused by [EdgeLow](../Erdos699/EdgeLow.lean) at 4, 5 and 6. The row cutoffs remain part of the hypotheses. |
| 12 | Reuse a pair estimate at a shorter width | [Ten.edge_sound](../Erdos699/TenTail.lean) has a width parameter up to 34. [SixPositionCaps](../Erdos699/SixPositionCaps.lean) already uses it at 6. |
| 13 | Eliminate a common zero of two polynomials | [SevenFourDet](../Erdos699/SevenFourDet.lean) compares the order and degree of a determinant. [EightAPDet](../Erdos699/EightAPDet.lean) reuses these two ingredients with its own parameters. |
| 14 | Prove nonvanishing by positivity | [SevenJetCombo](../Erdos699/SevenJetCombo.lean) uses an affine combination with nonnegative coefficients and positive constant term. [SevenJetProduct](../Erdos699/SevenJetProduct.lean) permits polynomial multipliers, as in [102B](../Erdos699/SevenJet102B.lean). |
| 15 | Check many Taylor coefficients by one divisibility test | [valid_of_packed](../Erdos699/SevenJetPack.lean) uses distinct digit positions and a strict bound on coefficient size. [widePack_eq](../Erdos699/SevenJetDenseWide.lean) bridges representations. The original grid restriction must be checked separately. |
| 16 | Control the cost of common factors over many primes | [SevenPrimeMass](../Erdos699/SevenPrimeMass.lean) and [SevenSharp39](../Erdos699/SevenSharp39.lean) supply divisibility and a Chebyshev estimate. [EightFreshCarry](../Erdos699/EightFreshCarry35_26_55_32.lean) uses the latter. |
| 17 | Eliminate a linear term between three shifted integers | [positions](../Erdos699/NineTriplePosition.lean) and [any_positions_gain](../Erdos699/NineGain.lean) account for the common factor before the comparison. See the [eighth-column application](../Erdos699/EightTripleA.lean). |
| 18 | Combine inequalities with truncated terms | [SevenForest](../Erdos699/SevenForest.lean) expands choices and verifies linear contradictions. [NineCombine](../Erdos699/NineCombine.lean) combines rows and [NineSharp](../Erdos699/NineSharp.lean) retains the slack in a single row. |

## Choosing a method before starting a search

* **A small prime set.** Start with steps 1–3. At $i=3$ the only possible small prime is 2. A bound that saves a factor for every prime except the largest saves nothing here. The two exterior positions in section 2 give information that the product estimate misses.
* **Many possible placements.** Try steps 5–8 before splitting by placement. The width-seven estimates in section 4 only require the relevant powers to occur inside that window. Keeping the estimates separate from the final contradiction at seven allows them to apply at six and eight.
* **Many possible weights.** Use step 18 and section 5. In the two-coordinate example, one proof gives the optimum for every pair of nonnegative integer weights. Changing the weights no longer requires a new search over the possible coordinates.
* **A long chain of exceptional rows.** Keep the growth proof fixed. Sections 6–7 change the interpolation orders and the resulting upper bound on the span. The same counting lemma accepts either bound, so subsequent improvements can be tested on the same cells.

## Further deductions checked in Lean

### 1. Compare centered products

For $i\le j\le n$, [gcd_lower](../Erdos699/CenteredRatio.lean) gives

$$
(2n+1-i)^i\le G(2j+1-i)^i.
$$

Pair the first and last factors in the descending product. For $k=i-1$ use $(2x-k)^2=4x(x-k)+k^2$ at $x=n,j$. Removing the pair decreases both upper arguments by one and the length by two, leaving both doubled midpoints unchanged. The divisibility in step 1 now gives the result.

For $2\le i\le j\le n/2$ this proves the strict bound $G>2^i$. At $i=1$ equality is possible, for example at $n=4,j=2$. At $i=6$ the upper bound in section 3 gives a necessary condition $294(2n-5)^6\le n^3(2j-5)^6$ when $n\ge8192$.

### 2. Move a solved column across the two ends

Put $D_k(p)=p^2$ when $p=k$ and $D_k(p)=p$ otherwise. Suppose the pair at $i$ fails and a larger column $i<k<j$ is proved for the second index $j$ in every admissible row. The [two-sided theorem](../Erdos699/ColumnBorder.lean) gives distinct primes $p,q\ge k$ and integers $a,t$ such that

$$
1\le a,\quad i\le t,\quad a+t\le k,\qquad
D_k(p)\mid n+a,\quad D_k(q)\mid n-t,\quad q\mid\binom nj .
$$

For each $0\le u\le k-i$, use column $k$ in row $n+u$. The witness has residue $r=(n+u)\bmod D_k(p)<k$. If $r<u$, the hit is above $n$. Otherwise $p$ does not divide $\binom{n+u}{u}$ and the binomial identity transfers its divisibility to $\binom nj$. Failure at $i$ forces $r-u\ge i$. Take the first upper hit and use the preceding shift for the lower hit. Their distance is at most $k$, strictly less than either modulus. The two primes must differ.

[ColumnBorderCases](../Erdos699/ColumnBorderCases.lean) uses the ratio theorem for small $j$, so these consequences have no additional cutoff.

| Failure | Necessary condition |
|---|---|
| $i=3,4,5$ | Use $k=7$. The two hits must have total distance at most 7. |
| $i=6$ | The hits are exactly $n+1,n-6$. A hit at the prime 7 requires $49$ to divide that integer. |
| $i=8$ | The hits are exactly $n+1,n-8$, each with a prime at least 11. The lower prime divides $\binom nj$. |

In particular the eighth column holds whenever every prime factor of $n+1$ is at most 7. The older [outer_factor](../Erdos699/EightResidues.lean) only supplied the lower hit for $j>9$.

### 3. Keep the index factor and weight the prime powers

Write $P_p(n,i)$ for the largest power of $p$ dividing one of $n,n-1,\ldots,n-i+1$. The [carry argument](../Erdos699/PeakDivisor.lean) gives
$v_p(i\binom ni)\le v_p(P_p(n,i))$. The first $v_p(i)$ levels cannot carry. Thus under failure, for every $d\mid i$ supported on primes below $i$,

$$
dG\mid\prod_{p<i}P_p(n,i).
$$

For $n\ge8192$ at most one of the six bases $2,3,5,7,11,13$ has its 34-term peak above $n/7$. Give a subset nonnegative integer weights $w_p$. With $W=\sum w_p$, the saving is $7^{W-\max w_p}$, since the one exceptional base costs at most the largest weight. The [weighted theorem](../Erdos699/PeakDivisor.lean) includes the empty set with zero maximum.

| $i$ | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|
| Necessary upper bound for $G$ | $n$ | $n^2/28$ | $n^2/7$ | $n^3/294$ | $n^4/2744$ |

At 3 this recovers the elementary bound. At 4 one can instead use [the large-row estimate](../Erdos699/EdgePowers.lean) for $n\ge2^{1024}$. Keeping the exact exponent gives $269/480$ in place of $14/25$. Keeping the factor 4 gives the further improvement $4^{120}n^{269}\le j^{480}$.

### 4. Move a prime-power estimate to a shorter window

The [window comparison](../Erdos699/WindowCaps.lean) requires only that the selected powers divide terms inside the comparison interval. If $P_p(n,i)\mid n-(s+t)$, $t<w\le n-s$ and $n-s>1$, then for every scale $d$,

$$
\left\lceil\log_n P_p(n,i)^d\right\rceil
\le \left\lceil\log_{n-s} P_p(n-s,w)^d\right\rceil .
$$

At width 6 and $n\ge 2^{524288}$ the product of the peaks at $2,3,5$ raised to 2400 is at most $n^{5522}$. For distinct $p,q$ among those primes,
$P_p(n,6)^{2400}\le n^{2028}$ or $P_q(n,6)^{2400}\le n^{1768}$. Neither assertion assumes failure.

For an eighth-column failure write $x=(x_2,x_3,x_5,x_7)$ for the four lower levels at scale $10^6$ used in [the existing count](../Erdos699/EightTransferCount.lean). These levels use width nine, with one subtracted from the ceiling and a floor at zero. The earlier position restrictions and the equality of the selected peaks put the first three powers inside the first seven terms. The [rescaling argument](../Erdos699/EightWindowCaps.lean) now yields

$$
x_2+x_5\le1581666,\quad x_3+x_5\le1535833,\quad
x_2+x_3+x_5\le2300833,\quad x_7\ge169751.
$$

The last bound follows from $\sum x_p\ge2470584$. The previous lower bound in the count was $148584$. One cannot transfer the contradiction from column seven itself, which needs failure at seven.

### 5. Charge a coordinate only once across multiple inequalities

In [combine](../Erdos699/CappedCombination.lean), row $r$ requires a decrease of at least $e_r$ from its value at an upper corner $A$. Truncate the decrease contributed by each coordinate at $e_r$. If the combined decreases with nonnegative integer multipliers $k_r$ at a coordinate $i$ never exceed $m_i(A_i-t)$ for the same choice of $t$, summing gives

$$
\sum_i m_i x_i+\sum_r k_r e_r\le\sum_i m_i A_i.
$$

This works for arbitrary finite families and natural-valued score functions. The four inequalities numbered 1, 4, 11 and 12 in [EightEarly37](../Erdos699/EightEarly37.lean) with multipliers $13,25,32,750$ give $4b+3d\le6512073$ for the levels at 3 and 7. Using only the earlier sum bound $b+d\le1878018$ and $b\le999999$ gives $4b+3d=3(b+d)+b\le6634053$. The new inequality holds at width eight for every $n\ge2^{100000000}$.

A separate proof in the same file computes the exact maximum of **any nonnegative integer linear objective** on the box $0\le b,d\le999999$ subject to the twelve inequalities. The box contains $10^{12}$ integer pairs before imposing the constraints. Evaluate the objective at just three points and take the largest value.

| $b$ | $d$ |
|---:|---:|
| 878019 | 999999 |
| 958115 | 863339 |
| 999999 | 683970 |

All three points satisfy the twelve inequalities. There is no claim that a binomial row realizes any of them. This two-coordinate result is independent of the row count below.

### 6. Redistribute without increasing the total order

Let $x_i,y_i$ be nonnegative integers on a finite set of size $d$. Put $C=\sum_i\min(x_i,y_i)$ and $T=\min(\sum_i x_i,\sum_i y_i)$. Suppose $0\le L\le M$, $M>0$, $x_i\le M$ at donors $x_i>y_i$ and $x_i\ge L$ at receivers $x_i<y_i$. For each natural $h$, [exact_budget](../Erdos699/ExactOrders.lean) provides integer orders $K_i\ge0$ with

$$
\sum_i K_i\le dh,\qquad
\sum_i\min(K_i x_i,h y_i)
\ge h\left(C+\frac LM(T-C)\right)-\max(d-1,0)L .
$$

Round each available transfer $h(x_i-y_i)_+/M$ and each requested transfer $h(y_i-x_i)_+/M$ down separately. Transfer the smaller of the two integer totals. If both sides participate, each total has at most $d-1$ nonzero summands. Taking the minimum charges the rounding loss only once. The [earlier version](../Erdos699/OrderTransfer.lean) spends up to $d-1$ extra orders to avoid a loss in value.

For $d=4$ the new result lets us reserve two further Taylor conditions at each prime and stay within $4h+8=4(h+2)$. [interpolate_orders](../Erdos699/ShortOrders.lean) permits unequal orders in precisely this shorter space. This is the reason for accepting the loss of $3L$.

### 7. Reuse the same cells with a sharper threshold

Let $R$ be the reconstructed coordinates in a cell and $S=\sum x_p\ge T_0=2470584$. If $x_i+x_j\le B$ and $k,l$ are the other coordinates, the frame estimate $4x_l+T_0\le S+R_l$ gives

$$
x_k\ge T_0-B-\lfloor R_l/4\rfloor.
$$

[WindowFloor](../Erdos699/WindowFloor.lean) uses all three complementary pairs for each coordinate and the earlier lower bounds. Take the minimum of the resulting four bounds as $L$ and put $b=\lfloor120584L/10^6\rfloor$. For two failures $n<m$ in this cell, $h=\lfloor\log_n m\rfloor$ cannot satisfy both $h\ge20$ and

$$
41(h+2)+10^6\big(2(h+2)+\lfloor28(h+2)/83\rfloor-1\big)+3L
<(2350000+b)h.
$$

For $h\ge394$ this follows from the old gap theorem. For smaller $h$ the three Taylor coefficients would all vanish by size and divisibility, violating the [nonvanishing theorem](../Erdos699/EightShortHeight.lean). See [EightExactGap](../Erdos699/EightExactGap.lean).

[EightExactBudget](../Erdos699/EightExactBudget.lean) proves the inequality for every $h$ at or above
$\max(20,1+\lfloor(3675000+3L)/(12600+b)\rfloor)$. Its general lemma `retreat_spec` can then lower a proved threshold one integer at a time while the preceding case passes. It needs no assumption of monotonicity. The application makes at most twelve such steps. Stopping early leaves a valid bound.

The [general counting lemma](../Erdos699/EightTransferCount.lean) accepts a span and a chain length for each cell. [EightExactCount](../Erdos699/EightExactCount.lean) sums the new costs over the same 354 cells. No new enumeration of row numbers is involved.

| Estimate | Upper bound on the number of distinct exceptional rows for all $i\ge7$ |
|---|---:|
| [Common span](../Erdos699/EightProfileCount5854.lean) | 5,854 |
| [Redistribution with extra orders](../Erdos699/EightTransferCount.lean) | 4,746 |
| [Exact order budget and shorter spans](../Erdos699/EightExactCount.lean) | 4,425 |
| [Pair estimates and translation within a cell](../Erdos699/ProjectedCount.lean) | **4,211** |

This last theorem bounds every finite set of distinct exceptional rows. A set containing more rows would have a finite subset of size 4,212, which is impossible. It gives no last possible row number and eliminates no individual placement. The list of 68 candidates and the joint bound of 65 therefore remain in force.
