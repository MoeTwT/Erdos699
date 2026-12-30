# Erdős Problem 699 in Lean 4

**English** · [简体中文](README.zh-CN.md)

**Open.** The proofs here reduce the problem to five possible values of the smaller index, $i\in\{3,4,5,6,8\}$. No counterexample is known to this project. A successful verification run checks the results in the repository. The audit reports the status of the original problem separately.

[Original statement](Erdos699/Target.lean) · [Reduction](Erdos699/Reduction.lean) · [Index eight](#index-eight) · [Verification](#verification) · [Actions](https://github.com/MoeTwT/Erdos699/actions)

## The question

Pick two binomial coefficients from the first half of the same row of Pascal's triangle. For all natural numbers $1\le i<j\le\lfloor n/2\rfloor$, must there be a prime $p\ge i$ dividing both coefficients?

$$
\exists\,p\text{ prime},\qquad p\ge i\quad\text{and}\quad
p\mid\gcd\!\left(\binom{n}{i},\binom{n}{j}\right).
$$

The equality case $p=i$ matters. When $(n,i,j)=(16,2,6)$, the two coefficients are $120$ and $8008$. Their greatest common divisor is $8$, so $p=2$ is the only possible witness.

[`Erdos699.Statement`](Erdos699/Target.lean) preserves the [original Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/699.lean). Defining this proposition introduces no assumption that it is true. The stricter variant with $p>i$ and finitely many exceptions is a separate question.

## What has been proved

A **row** is exceptional if at least one admissible pair $(i,j)$ fails. A **column** fixes the smaller index $i$ and allows all admissible $n,j$.

| Range | Verified result | Lean source |
|---|---|---|
| $i=7$ | Every admissible row and second index | [SevenClosure](Erdos699/SevenClosure.lean) |
| $i=9$ | The last possible configuration, `0312`, is excluded | [NineClosure](Erdos699/NineClosure.lean) · [NineCase0312](Erdos699/NineCase0312.lean) |
| $i\ge10$ | Every admissible triple, including the separate proof for $i=14$ | [Reduction](Erdos699/Reduction.lean) · [FourteenClosure](Erdos699/FourteenClosure.lean) |
| $i=8$ | At most **3,857 rows** and **127,283 triples** in total. At most **64** of the 68 listed placements can occur together. | [Rows](Erdos699/EightSpanTotal.lean) · [Triples](Erdos699/EightJointTotal.lean) · [Placements](Erdos699/EightOrders64.lean) |
| All $i$ | Every row divisible by none of $4,9,25,49$, including every squarefree row | [Reduction](Erdos699/Reduction.lean) |
| All $i$ | Every pair with $j\le12i$, either of the two central choices for $j$, or $n-2\le3j\le n+i+1$ | [Ratio bound](Erdos699/OmaBand.lean) · [Middle](Erdos699/Middle.lean) · [Third](Erdos699/Third.lean) |

The equivalence [`reduction_le_eight`](Erdos699/Reduction.lean) gives a precise remaining goal. Among other conditions, a counterexample must satisfy

$$
i\in\{3,4,5,6,8\},\qquad 12i<j,\qquad
j+1<\lfloor n/2\rfloor,\qquad n\le j^2,
$$

and either $3j+2<n$ or $n+i+1<3j$. There is no general upper bound on $n$ in this reduction.

### Reusing the solved columns

The [guide to the solved columns](research/SolvedColumns.md) groups the earlier proofs into 18 methods and explains seven further applications. For example, [pairing the outer factors](Erdos699/CenteredRatio.lean) gives $\gcd(\binom ni,\binom nj)>2^i$ whenever $2\le i\le j\le n/2$. Applying the ninth column in two consecutive rows shows that [a failure at eight](Erdos699/ColumnBorderCases.lean) requires distinct primes of size at least 11 dividing $n+1$ and $n-8$, respectively. This proves the eighth column whenever all prime factors of $n+1$ are at most 7.

A [follow-up review of intermediate results](research/IntermediateResults.md) traces the hypotheses of individual lemmas. For example, many two-prime estimates used to exclude particular placements apply without any assumption on the placement. Using them together improves the bounds at six and eight.

### Restrictions from three consecutive offsets

For $i\ge3$, write $qj=an$ with $q>0$. When $4\mid n$ and every prime up to $i$ divides $n$, a counterexample must satisfy [$16(n-1)^3\le q^4$](Erdos699/RowAdjacent.lean). Keeping the third offset gives [stronger congruences](Erdos699/RowAdjacentLift.lean) for three of the open columns.

| Smaller index | Rows considered | Necessary condition for a counterexample |
|---|---|---|
| $4$ | $12\mid n$ | $2^{162}\mid n$ and $729\mid n-3$ |
| $5$ | $60\mid n$ | $2^{139}\mid n$ and $729\mid n-3$ |
| $6$ | $60\mid n$ | $729\mid n-3$ and at least one of $2^{139}\mid n$ or $25\mid n$ |

The conditions apply to arbitrarily large rows in the indicated families. The [derivation](research/TransferMethods.md) explains how the finite tables of exponents enter the proof.

### Density across all columns

Let $E(N)$ count the distinct exceptional rows $n\le N$, allowing different indices on different rows. [Density.lean](Erdos699/Density.lean) gives four explicit bounds. The last one in particular implies that the proportion of exceptional rows tends to zero.

| Threshold | Upper bound on $E(N)$ |
|---|---|
| $N\ge 2^{5125}$ | $20N^{1/5}$ |
| $N\ge 2^{5256}$ | $150016N^{7/36}$ |
| $N\ge 2^{5301}$ | $15855616N^{11/57}$ |
| $N\ge 2^{5304}$ | $1472064N^{5/26}$ |

## Index eight

The [initial range proof](Erdos699/EightEarly.lean) covers $n<2^{100000000}$. For larger rows, the four digits used in the proof record the residues of $n$ modulo $8,27,125,343$, in that order. A candidate must satisfy additional restrictions, including that the four residues are distinct. The Chinese remainder theorem turns each surviving tuple into one class modulo $210^3=9{,}261{,}000$.

For example, `0162` means $n\equiv0\pmod 8$, $n\equiv1\pmod{27}$, $n\equiv6\pmod{125}$ and $n\equiv2\pmod{343}$. Together these say $n\equiv2{,}256{,}256\pmod{9{,}261{,}000}$.

The [exclusion of `0162`](Erdos699/EightOrd0162.lean) holds for every admissible $j$. If a counterexample existed, the four integer exponents $(a,b,c,d)$ in the proof would give incompatible bounds on the same linear form $L=227a+202b+72c+170d$.

- A [degree-188 interpolation argument](Erdos699/EightOrd0162Lower.lean) gives $L\ge486999103$.
- Nine [determinant estimates](Erdos699/EightOrd0162Prices.lean), a [finite partition of the exponent ranges](Erdos699/EightOrd0162Tree.lean) and an earlier degree-164 construction give [$L<486998000$](Erdos699/EightOrd0162Upper.lean).

The resulting [table of 68 classes](Erdos699/EightTable68.lean) is a necessary condition for a counterexample. In particular, [the conclusion holds](Erdos699/EightOrders68.lean) for every $i\ge7$ if any of the following conditions holds.

- $n\bmod125\ge6$
- $n\bmod25=6$
- $n\bmod45=1$

### A joint bound for `0612` and `0216`

**At most one distinct row in the union of these two classes can be exceptional for any $i\ge7$.** The [uniqueness theorem](Erdos699/EightOrdTwo.lean) allows different second indices in the two rows. It places no upper bound on either row.

| Placement | Residue of $n$ modulo $9{,}261{,}000$ |
|---|---|
| `0612` | $143{,}376$ |
| `0216` | $6{,}376{,}376$ |

Suppose two such rows satisfy $n<m$. If their placements agree, the [shared prime powers](Erdos699/EightShortGap.lean) imply $n^{2719}\le m^{1000}$. If the placements differ, the positions for 2 and 5 still agree, giving [$n^{1474}\le m^{1000}$](Erdos699/EightShortCrossGrowth.lean). Interpolation [rules out $m\ge n^7$](Erdos699/EightShortBand.lean). For smaller $m$, eight explicit polynomials cover [nine intervals for matching placements](Erdos699/EightShortLink.lean) and [eleven for different placements](Erdos699/EightShortCross.lean). In every interval, divisibility forces a positive integer to exceed its upper bound.

The [two possible 67-class covers](Erdos699/EightTwoCount.lean) follow by dropping one member of this pair. A second group gives a further reduction.

### A joint bound for `2015`, `5102` and `1025`

**At most one exceptional row for $i\ge7$ can belong to the following three classes combined.** In particular, [at least two of the three classes satisfy the conjecture throughout](Erdos699/EightThreeClasses.lean). The proof permits different second indices and arbitrarily large rows.

| Placement | Residue of $n$ modulo $9{,}261{,}000$ |
|---|---|
| `2015` | $8{,}419{,}626$ |
| `5102` | $5{,}303{,}125$ |
| `1025` | $1{,}377$ |

The [height bound](Erdos699/EightHeightLarge.lean) applies to all three classes and to `0216`. An exceptional row in any of them must satisfy $n\ge2^{1100000000}$. Its four residues [remain unchanged](Erdos699/Eight025Powers.lean) when the exponent 3 on each prime is replaced by a common integer $k$ with $3\le k\le92{,}900{,}000$.

Large primes in a counterexample would have to give [at least 23 distinct residue points](Erdos699/EightBalanceConclusion.lean) in each of these classes and [at least 27 in `5102`](Erdos699/EightTwentySeven5102.lean). For `5102`, the [bound on the other index](Erdos699/EightColumnHigh5102.lean) is $j^{1000000}>n^{968387}$. Each of $j,j-1,j-2,n-j,n-j-1,n-j-2$ would also need [two prime divisors larger than 7 giving different residues of $n$](Erdos699/EightLabels5102.lean). The [proof and thresholds for all three cases](research/IntermediateResults.md#8-counting-residue-points) are available in the research notes.

Write $g=\gcd(n-t,j-s)$ at a residue point $(t,s)$. At least 23 points (27 in `5102`) satisfy $g^{1000000}>n^{1997}$. The [quartic argument](research/IntermediateResults.md#15-excluding-a-quartic-at-a-single-candidate) places at least 14 of them on rows $3,4,6,7$ and at least 15 off any line through two grid points. [Two independent quintics](research/IntermediateResults.md#16-excluding-nineteen-strong-marks) rule out a total of 19 without imposing any upper bound on $n$ or $j$.

Exactly 20 would force [an irreducible quintic](Erdos699/EightQuintUnique.lean) through the marks and $(n,j)$. On each of four rows it would split into five linear factors, counted with multiplicity. The [interpolation and line tests](research/IntermediateResults.md#17-excluding-twenty-strong-marks) rule out all such sections. Lean checks the reduction for arbitrary $n,j$ and both possible labels on row 1.

Exactly 21 would force a curve of degree 6 through 9. [Simultaneous contact and crossing tests](research/IntermediateResults.md#19-excluding-twenty-one-strong-marks) exclude all four degrees. The [result for 5102](Erdos699/EightWideConclusion.lean) also holds for 2015 and 1025.

[Nonuniform interpolation](research/IntermediateResults.md#20-excluding-twenty-two-strong-marks) excludes exactly 22 in all three classes. For `5102`, [two intersection bounds](research/IntermediateResults.md#21-the-degree-thirteen-test-for-5102) also exclude exactly 23. [A degree-20 interpolation argument](research/IntermediateResults.md#22-excluding-twenty-four-strong-marks-in-5102) excludes exactly 24 by ruling out 49 possible multiplicity patterns. For `5102`, the four free rows contain [at least 17 strong marks](Erdos699/EightSeventeenFree.lean). [Each free row has at least four](Erdos699/EightAllFour.lean), so all four positions on row 3 are strong. This holds for any total number of strong marks.

For any number of marks in `5102`, a [nonzero integer polynomial of total degree at most 21](research/IntermediateResults.md#27-degree-twenty-one-in-5102) with coefficients bounded in absolute value by $2^{3848}$ cannot vanish at a candidate $(n,j)$. [Balanced row orders and projections](research/IntermediateResults.md#28-excluding-twenty-five-strong-marks-in-5102) exclude all 76 possible row counts at 25 strong marks. [The argument for three marks on one row](research/IntermediateResults.md#26-four-strong-marks-on-every-free-row-in-5102) uses contact with curves of degree up to 27. The cases with at least 27 marks in `5102` and at least 23 in the other two classes remain open.

In `5102`, [nonvanishing through degree 27](research/IntermediateResults.md#31-degree-27-in-5102) holds with coefficient bound $2^{3848}$. Four marks have fixed positions. At least [one of offsets 2 and 5 on row 7](Erdos699/EightJetStrongFlankSeven.lean) is also mandatory. The [row counts $(1,2,1,4,5,2,7,4)$](Erdos699/EightJetExclude74.lean) and [two further layouts](Erdos699/EightJetExcludeC.lean) are excluded.

For $5102$ there is also [one divisor](Erdos699/EightSoloPrimeWindow.lean) $d>n^2$ of $\binom n8$ coprime to $\binom nj$ that divides **both** $\binom n{j-k}$ and $\binom n{j+k}$ for **every** $4\le k\le87{,}308{,}240$. These necessary conditions leave the three classes open.

Suppose that two rows $n<m$ violate the conjecture in the three classes. The [lower estimate](Erdos699/EightThreeGrowth.lean) gives $n^{1900}\le m^{1000}$, with $1900$ replaced by $2719$ when the placements agree. A [variable-degree interpolation argument](Erdos699/EightThreeSpan.lean) gives $m<n^{10}$. The [uniqueness proof](Erdos699/EightTripleUnique.lean) rules out the remaining range using 59 intervals for the nine ordered pairs of placements. Each interval covers all rows in its range of logarithmic ratios.

The [four-row argument](research/IntermediateResults.md#39-excluding-exactly-26-strong-marks) eliminates the last row vector at 26 marks in 5102. At 27 marks the [three remaining row vectors](research/IntermediateResults.md#40-three-row-vectors-at-27-marks) are 12245256, 12245265 and 12345255. A [restriction on row 7](research/IntermediateResults.md#41-the-ends-of-row-seven) excludes two reflected layouts in 12345255. A [second restriction](research/IntermediateResults.md#42-linked-positions-on-rows-five-and-seven) links the middle of row 5 to the flanks of row 7. For any mark count, rows 1 and 4 are full. Rows 2 and 5 each contain at least two marks. Rows 6 and 7 together contain at least ten. On row 6, positions 2, 3 and 4 are [always strong](research/IntermediateResults.md#34-a-7-adic-restriction-on-both-columns).

[Exact row products and a normalized Pascal block](research/IntermediateResults.md#43-exact-row-products-and-a-normalized-pascal-block) give necessary conditions even when every grid position is strong. In 5102, the products of all grid gcds in rows 4 and 7 satisfy $G_7(n-4)=24G_4(n-7)$.

A [row test for 5102](research/IntermediateResults.md#44-a-digit-test-for-5102) applies to all layouts. For each prime dividing $(n-3)/2$, take its full power $q$ in that integer. Multiply the powers for which $n\not\equiv q+3\pmod{q^2}$ to get $B$. If $B\le2^{119}c$ and $c^{9000000}\le n^{6249735}$ for some natural number $c$, the [four-peak estimate](Erdos699/EightPascalBaseUnits.lean) proves the required common prime exists for every $8<j\le n/2$.

In any remaining failure, [the primes in a set of 14 cells must supply higher digits](research/IntermediateResults.md#45-forced-higher-digits-in-5102) at which a block $d$ splits as $u+(d-u)$ with $0<u<d$ and $2u\ne d$. Counting each such missing level once gives the [two-column product bound](Erdos699/EightLiftPaired.lean) $M^{11000000}>n^{495842}$. This restriction and a [second row test](Erdos699/EightLiftJoint76.lean) leave 5102 open.

The [two-direction test](research/IntermediateResults.md#46-two-directions-at-a-strong-mark-in-5102) forces a fixed strong mark outside row 5 in any failure at 5102. At that mark every two directions $(d,u)$ with $1\le d\le1024$ and $0\le u\le1024$ leave a product $M_{ts}$ satisfying $M_{ts}^{44000000}>n^{89841}$. A [test using only the digits of the row](Erdos699/EightTangentTwo.lean) allows up to two primes per offset and deducts the extra levels that their digits guarantee.

A [second interpolation argument](research/IntermediateResults.md#47-reduced-slopes-in-the-fourteen-active-cells) locates an obstruction within the 14 active cells. Write $n\bmod q^2=dq+t$ and $j\bmod q^2=uq+s$ for each full prime power $q$ in the cell. In any failure at 5102, at least one active strong mark must have a reduced fraction $u/d$ of denominator greater than $2^{40}$ or at least three distinct fractions. The [Lean proof](Erdos699/EightFocusSlopes.lean) allows arbitrarily many primes to share a fraction.

Allowing [three directions](research/IntermediateResults.md#48-three-directions-at-one-mark-in-5102) gives a separate condition on 21 cells. At least one strong mark there has a denominator greater than $2^{40}$ or at least four different reduced slopes. The two marks need not coincide. Neither test excludes every layout.

A [disjoint set of twelve cells](research/IntermediateResults.md#49-two-distinct-marks-and-a-conditional-prime-count) forces a second strong mark outside the fourteen active cells. Combining the two marks with the three-direction test gives a [new alternative](Erdos699/EightOuterAlternative.lean). Either one of the 26 cells has a strong mark with a reduced denominator above $2^{40}$, or $\binom n8$ has at least 36 distinct prime divisors. The unconditional bound remains 31.

A [row test independent of the column](research/IntermediateResults.md#50-a-row-test-using-the-second-block-of-one-or-two-prime-powers) follows. In any failure with fewer than 36 distinct prime factors of $\binom n8$, some prime $p>8$ dividing it has full power $q=\max_{0\le t<8}p^{v_p(n-t)}$ satisfying $q^{1000000}>n^{1633}$ and $2^{40}<\lfloor(n\bmod q^2)/q\rfloor<q$. With fewer than 33 factors, [two different primes](Erdos699/EightSparseAlternative.lean) must meet the same requirements.

Allowing any six cells to have full vanishing conditions forces [seven distinct strong marks](research/IntermediateResults.md#51-seven-strong-marks-by-varying-the-interpolation-conditions) with a uniform two-direction bound. Write $C$ for the number of distinct prime factors of $\binom n8$. Among these primes, let $N_k$ count those with $p>8$, $\lfloor(n\bmod q^2)/q\rfloor>2^{40}$ and $q^{1000000}>n^k$. The [weighted row test](Erdos699/EightAdaptRow.lean) gives $C+N_{1036}+N_{2073}\ge45$. If $C=31$, at least seven primes meet the higher threshold. If $N_{1036}=0$, then $C\ge46$. These restrictions still leave 5102 open.

A [simultaneous congruence at offset three](research/IntermediateResults.md#52-a-simultaneous-congruence-for-the-second-blocks-at-offset-three) links the second blocks without a fixed cutoff. Put $m=(n-3)/2$ and $r=\omega(m)$. For $p\mid m$ let $q_p=p^{v_p(m)}$ and $d_p=\lfloor(n\bmod q_p^2)/q_p\rfloor$. For every positive common multiple $D$ of the $d_p$, some $p$ satisfies $q_pd_p\le2rD$. If all the blocks are equal, [a failure requires both](Erdos699/EightBlockConstant.lean) $r\ge12$ and $C\ge39$.

### Combining the two groups

**At most one exceptional row can occur across all five placements** `0612`, `0216`, `2015`, `5102` and `1025`. On that row there are [at most 12 failing values of $j$](Erdos699/EightOrders64.lean). The separate caps in that order are [12, 11, 11, 9 and 12](Erdos699/EightSplitCaps.lean).

The [joint proof](Erdos699/EightSpanCrossUnique.lean) treats both orders of each pair drawn from different groups. For two exceptional rows $n<m$, the [lower bound](Erdos699/EightSpanCrossLow.lean) gives $n^{1650}\le m^{1000}$ and the [upper bound](Erdos699/EightSpanCrossUpper.lean) gives $m<n^{10}$. The [69 interval certificates](Erdos699/EightSplitCrossMiddle.lean) exclude the overlap for all twelve ordered pairs.

Consequently [one of five 64-class lists](Erdos699/EightOrders64.lean) covers every failure with $i\ge7$. Which four entries can be dropped remains unknown. The explicit list still has 68 entries.

| Range of rows | Exceptional rows | Exceptional triples |
|---|---:|---:|
| Any $210^k$ consecutive rows, $3\le k\le1{,}500{,}000$ | 64 | 1,448 |
| $n<2^{100000000\cdot2^t}$, $K=\lceil(137t+8)/100\rceil$ | $63K+1$ | $1436K+12$ |
| No restriction | 3,857 | 127,283 |

All entries are upper bounds. At $t=0$ the initial range theorem gives zero. The [local estimates](Erdos699/EightJointLocal.lean) count the other 63 placements separately. The [global result](Erdos699/EightJointTotal.lean) uses a different partition and gives no upper bound on the last possible exceptional row.

### Counting second indices on a fixed row

At a prime $p>7$ dividing $\binom n8$, set $t=n\bmod p$. Every failing second index has a label $j\bmod p$ in $\{0,\ldots,t\}$. Two failing indices with the same label coincide modulo the full prime power associated to $p$. A [larger-sieve argument](Erdos699/EightSplitCollision.lean) counts these coincidences and bounds their product by the product of column differences. Including both endpoints and all reflections gives [at most 82 failing second indices per row](Erdos699/EightJointColumns.lean).

Even a single failure must satisfy [a congruence restriction](research/IntermediateResults.md#13-affine-congruences-on-the-digit-set). For every $m\ge2$, the points $(n\bmod p,j\bmod p)$ cannot all lie on any line $y\equiv ax+b\pmod m$ or $x\equiv b\pmod m$. Lean also bounds the product of the prime powers outside the line.

For two failing indices $j<k$ on a single row, [the gap](Erdos699/EightJointGap.lean) satisfies $(k-j)^{1000000}>n^{338127}$. In addition, [the reduced ratio](Erdos699/EightJointRaysGCD.lean) satisfies $k^9>n\gcd(j,k)^9$. Both results allow arbitrary row size.

The [342 groups of exponent ranges](Erdos699/ProjectedCells.lean) previously gave [4,211 rows](Erdos699/ProjectedCount.lean). Reusing a degree-125 inequality gives [4,102](Erdos699/EightSpanCount.lean). Accounting separately for three Taylor coefficients gives [3,857](Erdos699/EightSpanTotal.lean). Multiplying each group's row bound by its own column bound and [summing](Erdos699/EightSplitTotal.lean) gives 127,283 triples. See the [derivation and proof files](research/IntermediateResults.md#12-counting-rows-and-triples).

[The first four methods](research/TransferMethods.md) · [Detailed argument and list of surviving tuples (Chinese)](research/EightMethod.md#剩余的-68-种排列)

### What polynomial interpolation can prove

A [proof over the field of seven elements](Erdos699/EightJetSevenApply.lean) excludes the previously tested degree-46 pattern in characteristic zero. A [degree-177 certificate](Erdos699/EightJetCore177.lean) gives an [inequality for every degree](Erdos699/EightJetTruncate.lean) by changing whole-row multiplicities. This restricts polynomial constructions for the three placements. It leaves each placement open.

The [finite interpolation test](Erdos699/JetDegree.lean) turns one simultaneous interpolation result into a bound for polynomials of every degree. On the 36 points $x,y\ge0$ with integer coordinates and $x+y<8$, [Lean proves](Erdos699/JetSimple.lean) that the sum of the orders of any nonzero polynomial in characteristic zero is at most eight times its degree.

The [new estimates at 3 and 5](Erdos699/EightPeakBoundary.lean) exclude both replacement profiles in the [earlier tests](research/IntermediateResults.md#6-revisiting-the-interpolation-tests-for-2015-5102-and-1025). A [test on parallel lines](Erdos699/JetParallel.lean) also rules out the earlier degree-66 multiplicities for a single irreducible curve. For two new numerical profiles, the [conditional degree ceilings](research/IntermediateResults.md#9-first-moments-on-parallel-lines) for a selected factor in `5102` are 80 and 175. If the line bounds hold for the product itself, [five lines suffice](Erdos699/JetRowLines.lean) to rule out strict row excess at every degree. All three placements remain open.

For the historical test depths $(0.72,0.71,0.72,0.72)$, the [optimal line bounds](Erdos699/JetOptimum.lean) are $68057/67200$ for 2015 and 1025, and $679547/672000$ for 5102. Lean checks both the thirteen lines attaining these coefficients and a lower bound for arbitrary finite line families with nonnegative rational weights in the stated model. Both coefficients exceed one. The [higher-order interpolation test](research/jet_cover/README.md) reaches one with two rank calculations outside Lean. This analysis does not remove a placement.

### A whole-row test using two adjacent integers

Suppose a prime power $P=p^e$ with $p\ge7$ divides $n-2$ and $P^2\ge 2(n-2)$. If $\gcd(n-1,210)=1$, the [original conclusion holds for every admissible pair on this row](Erdos699/OffsetTwoRows.lean). For instance, $n=210cP+2$ works for every $420c\le P$. The [proof](research/IntermediateResults.md#7-two-adjacent-integers-can-settle-a-whole-row) combines the digit test, divisibility at the preceding offset and the original table of 79 placements.

### Testing a row by its prime factors

A large prime means a prime larger than 7. Record the pair $(n\bmod p,j\bmod p)$ for every large prime $p$ dividing $\binom n8$. Several primes can give the same pair. A failure for any $i\ge7$ would require $i=8$ and all of the following lower bounds.

| Quantity | Any placement | `2015`, `1025` | `5102` |
|---|---:|---:|---:|
| [Distinct pairs](Erdos699/EightMixedMarks.lean) | 15 | [23](Erdos699/EightBalanceConclusion.lean) | [27](Erdos699/EightTwentySeven5102.lean) |
| [Large primes dividing both $\binom j8$ and $\binom{n-j}8$](Erdos699/EightMarkTests.lean) | 15 | 23 | 26 |
| [Distinct primes left in $\binom n8/\gcd(\binom n8,210^K)$](Erdos699/EightTotalFactors.lean), $0\le K\le1{,}963{,}023$ | 19 | [27](Erdos699/EightBalancePrime.lean) | [31](Erdos699/EightTwentySeven5102.lean) |

For the three named placements, the last two bounds in the bottom row hold all the way to $K=92{,}899{,}998$. Taking $K=0$ counts all prime factors without multiplicity. The third bound works because all four small primes survive the division. There is also a [test on a single integer](Erdos699/EightStripped.lean). If $n-t$ divides $210^{1499999}p^e$ for any $0\le t<8$, prime $p$ and natural number $e$, the row satisfies the conjecture for every admissible $i\ge7$.

For $M_{a,b}=\binom ja\binom{n-j}b$, the [residue point count](Erdos699/EightMixedMarks.lean) bounds the number of large primes common to $M_{a,b}$ and $\binom n8$. The lower bounds for **every** split of $a+b=8,7,6,5$ are respectively **15, 14, 12, 9**. For `2015` and `1025` they are [**23, 22, 20, 17**](Erdos699/EightBalancePrime.lean). For `5102` they are [**27, 26, 24, 21**](Erdos699/EightTwentySeven5102.lean). The [proof](research/IntermediateResults.md#8-counting-residue-points) counts the points in a triangle that a split can miss.

The [review of the six JSP-000569 search results](research/RepositoryReview.md#jsp-000569-与-erdős-699) compares the relevant hypotheses. The prime window in [PR #5094](https://github.com/TheJustinSunPrize/awards/pull/5094) also suggests a [prime-power criterion for all indices](Erdos699/PrimePowerWindow.lean). If $j<p^{b+1}$ and $n\bmod p^e<i$ for a prime $p$ and natural numbers $b<e$, both coefficients are divisible by $p^{e-b}$. This gives the required witness whenever $p\ge i$, even if $p\le j$.

### How many different second digits are needed?

The [Nekocafe theorem](Erdos699/Nekocafe.lean) applies to any $r\ge 2$ pairwise coprime bases $q_i>1$ with product $M$. Let $A$ be positive and coprime to $M$. If the second digits of $AM$ in those bases take $k$ distinct values, all at most $H$, then $\min_i q_i < ArH^{k-1}$. The [proof and sharper bound](research/IntermediateResults.md#53-the-nekocafe-theorem) count each distinct value once.

For three bases and $A=2$, an [explicit family](Erdos699/NekoSharp.lean) approaches the constant $6$ in $\min_i q_i < 6H^2$. It can also satisfy the row congruence for 5102. The [application to prime powers](Erdos699/EightNekocafe.lean) gives a necessary condition for a counterexample. The constructed rows have no asserted failing second index.

### Other open columns

| Index | A necessary condition for a counterexample | Further reading |
|---|---|---|
| $3$ | $2^{54}\mid n$ and $n>10^{20}$ | [Frontier](Erdos699/CubicFrontier.lean) · [Joint divisor bound](Erdos699/CubicMixedPart.lean) |
| $4$ | $32$ or $81$ divides $n$ | [Row powers](Erdos699/RowPowers.lean) |
| $5$ | $16$ or $27$ divides $n$ | [Row powers](Erdos699/RowPowers.lean) |
| $6$ | At least one of $8,27,25$ divides $n$ | [Row powers](Erdos699/RowSixPowers.lean) · [Method](research/SixMethod.md) |

For $i=4,5$ a failure requires [$n-2\le B_i(|3j-n|+1)^3$](Erdos699/ShiftedSlope.lean) with $B_4=1$ and $B_5=5$. At six, for $n\ge2^{100000000}$ a failure requires [$4^{150000}6^{25000}n^{94237}<(4j-5)^{150000}$](Erdos699/SixProjectedEdge.lean).

[MartiniRows.lean](Erdos699/MartiniRows.lean) derives the three additional row families from [Martini’s v0.6.1](https://github.com/rolottr/erdos-699-binomial-gcd/blob/v0.6.1/Solution.lean#L332-L349) using the existing results for $i=3$ and $i=4$. The [independent review](https://erdosproblemaday.com/submission/3xfdgf) concerns special cases. The full columns remain open here.

## Verification

The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) pin Lean and Mathlib to **4.37.1**. With Git, [elan](https://github.com/leanprover/elan) and a Bash shell installed, run the following from the repository root.

```bash
lake exe cache get
scripts/verify.sh
```

The script builds the Lean project and runs [Audit.lean](Audit.lean). The audit checks that the root imports the project modules, rejects project axioms and follows the transitive axiom dependencies of the theorems. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. It checks the types of the completed column results and, if present, the theorem `Erdos699.erdos_699` against the original statement.

| Audit output | Meaning |
|---|---|
| `ERDOS699_STATUS=open` | The checked partial results passed. The original theorem is absent. |
| `ERDOS699_STATUS=proved` | The original theorem is present and passed the type and axiom checks. |

To require the original theorem, run `scripts/verify.sh --require-solution`. It returns a nonzero exit status while the problem is open. For an additional kernel replay, run `scripts/replay.sh`. This launches a separate checker for each module and can take substantially longer than an incremental build.

The [GitHub Actions workflow](.github/workflows/lean.yml) runs on pushes, pull requests and manual dispatches. The manual form accepts a full commit SHA for a historical check. The workflow also cross-checks numerical certificates with Python. The [full command list](README.zh-CN.md#复核) includes optional GPU checks. These computations help reproduce the search. The claims above rely on the Lean proofs.

## Reading the repository

- [Erdos699.lean](Erdos699.lean) imports the formal development. Start with [Target](Erdos699/Target.lean) and [Reduction](Erdos699/Reduction.lean) for the statement and the exact remaining cases.
- The proof guides for [seven](research/SevenMethod.md), [eight](research/EightMethod.md), [nine](research/NineMethod.md) and [fourteen](research/FourteenMethod.md) explain the constructions in Chinese and link to the corresponding Lean files.
- The [Chinese research index](README.zh-CN.md) includes a more extensive theorem catalogue, calculations and a separate section on work that has yet to be formalized. A claim in a research note should be checked against its stated Lean theorem.

## Sources and attribution

The [Erdős Problems entry](https://www.erdosproblems.com/699) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) give the problem statement. This project draws on [Plasma AI's research](https://erdosproblems.ai/wiki/research/erdos_699), [Paul Lee's Lean development](https://github.com/Paulee314/erdos699-lean), [Edwin Jongsma's formalization](https://github.com/dionyziuz/erdos699-palomar) and the other work identified in the [source notes](README.zh-CN.md#来源和范围) and [repository review](research/RepositoryReview.md).

See the [Apache 2.0 text](LICENSES/Apache-2.0.txt), [Open Math Agents notice](LICENSES/OpenMathAgents-NOTICE.txt), [vendored cyclic height library](vendor/CyclicHeight/README.md) and the corresponding source headers for attribution and licensing.
