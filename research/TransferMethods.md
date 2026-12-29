# Four reusable arguments from earlier proofs

The [guide to the solved columns](SolvedColumns.md) places these four arguments in a wider inventory and explains the subsequent improvement from 4,746 to [4,425 exceptional rows](../Erdos699/EightExactCount.lean). A [further projection](IntermediateResults.md) reduces the bound to 4,211.

The original [statement](../Erdos699/Target.lean) is open. Throughout this note a failure at index $i$ means that $i<j\le n/2$ and no prime $p\ge i$ divides both binomial coefficients. The estimates below give necessary conditions on a failure. None assumes that a failure exists.

| Earlier computation | Reusable argument | Application |
|---|---|---|
| [Orders for 2061](../Erdos699/EightAdaptiveBudget.lean) | [Redistribute integer orders on any finite set](../Erdos699/OrderTransfer.lean) | [At most 4,746 rows across all $i\ge7$](../Erdos699/EightTransferCount.lean) |
| [Growth with fixed offsets](../Erdos699/EightGrowth.lean) | [Complementary subsets](../Erdos699/LayerCaps.lean) and [weights along a chain](../Erdos699/LayerPotential.lean) | A sharper bound below a variable cutoff |
| [One fixed rational slope](../Erdos699/RowSlope.lean) | [One product for three consecutive offsets](../Erdos699/RowAdjacent.lean) | [Powers of 2 and 3 in columns 4, 5 and 6](../Erdos699/RowAdjacentLift.lean) |
| [Uniform cost for the triangle](../Erdos699/EightFirst.lean) | [Exact valuations at all offsets](../Erdos699/TriangleShift.lean) | [Smaller constants for the same degree-40 polynomial](../Erdos699/TriangleEight.lean) |

## 1. Redistributing orders

Let $S$ have $d>0$ elements, with nonnegative integer levels $x_i,y_i$. Write

$$
C=\sum_{i\in S}\min(x_i,y_i),\qquad
T=\min\left(\sum_{i\in S}x_i,\sum_{i\in S}y_i\right).
$$

Take integers $0\le L\le M$, $M>0$. We need $x_i\le M$ only when $x_i>y_i$, and $x_i\ge L$ only when $x_i<y_i$. For every natural $h$ the theorem [redistribute](../Erdos699/OrderTransfer.lean) produces nonnegative integer orders $K_i$ with

$$
\sum_i K_i\le dh+d-1,\qquad
\sum_i\min(K_i x_i,h y_i)\ge h\left(C+\frac{L}{M}(T-C)\right).
$$

Start with $Mh$ units at each site, where $M$ units buy one order. Withdraw $h(x_i-y_i)_+$ units. At a donating site the remaining allocation still earns $hy_i$ because $x_i\le M$. Send exactly $h(T-C)$ units to the receiving sites, at most $h(y_i-x_i)_+$ per site. An allocation of $j$ such units raises the value at the receiving site by at least $jL/M$, even if the cap is reached. Round the final allocations up to whole orders. Each rounding costs less than one order, so the total number of orders is at most $dh+d-1$.

For example, $x=(8,4)$ and $y=(4,8)$ have $C=8$ and $T=12$. With $h=2,L=4,M=8$, the equal orders $(2,2)$ give 16. Moving one order gives $(1,3)$ and value 20. The same proof works for any number of sites.

### Rechecking the older 2061 estimate

Using only the old bounds $C\ge2302000$, $T\ge2590000$, $L=271845$ and $M=10^6$, [recover2061](../Erdos699/EightTransferGap.lean) gives at least $2380291h$ with at most $4h+3$ orders. The earlier bound was $2380000h$ using $4h+4$. This comparison is a statement about pairs of vectors. The later exclusion of 2061 is unnecessary.

### Applying it across all remaining placements

Use the [staggered cells](../Erdos699/EightAbsProfile.lean) for the four prime powers at $2,3,5,7$. All depths are measured in millionths. Within one cell, $C\ge2350000$ and $T\ge2470584$. Reconstruct the four coordinates $r_p$ from its center. For each prime, take the larger of $\lceil(r_p-482336)/4\rceil$ and the corresponding entry of $(98584,152584,82585,148584)$. The smallest of the four results is a [valid floor](../Erdos699/EightTransferCount.lean) $L$. The entry for 5 uses the bound on the sum for 2, 3 and 7 proved in Section 2.

The [four-prime estimate](../Erdos699/EightTransfer.lean) earns a bonus $b=\lfloor120584L/10^6\rfloor$ per unit of $h$. Set

$$
B=\max\left(116,1+\left\lfloor\frac{5013000}{12600+b}\right\rfloor\right).
$$

For failures $n<m$ in the cell, [upper](../Erdos699/EightTransferGap.lean) proves $m<n^B$. To see where the formula comes from, suppose $h=\lfloor\log_n m\rfloor\ge B$. For $h\ge394$ use the [existing upper bound](../Erdos699/EightMixedGap.lean). Otherwise choose $r=h+3$ and impose $K_p+2$ conditions at each pair of offsets. Their total is at most $4h+11<4r$. After shifting to $n$, the first three Taylor coefficients each retain at least $K_p$ orders at every prime. Their common divisibility bound exceeds their size bound because

$$
41r+10^6\bigl(2r+\lfloor28r/83\rfloor-2\bigr)<(2350000+b)h.
$$

All three must vanish, contradicting the [quadratic elimination theorem](../Erdos699/EightAdaptiveHeight.lean). The two rows can have different offsets and different second indices.

For each retained center take the better of the two old lower growth rates $16/13$ and [speed](../Erdos699/EightProfileSpeed.lean) divided by $4000004$. If this rate raised to $k$ is at least $B$, a chain of $k+1$ rows contradicts the upper bound. The [finite sum](../Erdos699/EightTransferCells.lean) runs over the same 354 centers as the [5,854-row proof](../Erdos699/EightProfileCount5854.lean). The [result for arbitrary finite sets](../Erdos699/EightTransferCount.lean) excludes the existence of 4,747 distinct exceptional rows without imposing a cutoff on any row.

## 2. Remembering one coordinate and the two endpoints

For two vectors, select the subset on which $u x_i\le v y_i$. The sum of the minima then equals $u$ times the first vector's sum on this subset plus $v$ times the second vector's sum on its complement. When the available lower bounds depend only on subset size and whether one marked coordinate occurs, [overlap](../Erdos699/LayerCaps.lean) needs only those two pieces of information.

Here the marked prime is 3. Only the pair $3,7$ has an upper bound above $1664957$. Two complementary pairs cannot both use that weaker estimate. Eight inequalities from the older interpolation table also give $x_2+x_3+x_7\le2387999$, so $x_5\ge82585$. Two exceptional rows $n<m$ with matching placements must satisfy $n^{109}\le(m-n)^{68}$.

The next argument uses the fact that a small coordinate on one row constrains both of its neighbors in the chain. Put $W(n)=27$ if $\min(x_2,x_5)\le120000$, and $26$ otherwise. The [weighted inequality](../Erdos699/LayerPotential.lean) is

$$
n^{83W(n)}\le(m-n)^{50W(m)}\le m^{50W(m)}.
$$

Apply this to $n^{W(n)}$ along a chain. Only the endpoint ratio $27/26$ remains. Below $2^{100000000\cdot 2^t}$ at most $k$ rows can have the same placement whenever $27\cdot 2^t\cdot 50^k\le26\cdot83^k$. After using [the two joint uniqueness results](../Erdos699/EightThreeCount.lean) this gives $63\lceil(137t+8)/100\rceil+2$ rows. At $t=10$ the bound is 884, down from 1,073. At $t=0$ [the initial range theorem](../Erdos699/EightEarly.lean) gives zero.

## 3. Using three offsets together

Write $qj=an$ with $q>0$ and $b=q-a$. An [allowed](../Erdos699/RowSlope.lean) number for $n-t$ is a positive integer containing each prime power $p^e\mid n-t$ with $p<i$ or $p^e\le i$. Use $A,B,C$ for the respective allowances at $t=1,2,3$. This convention handles the prime boundary $p=i$.

For any remaining prime power dividing $n-t$, the residues of $j$ and $n-j$ must sum to $t$. Otherwise a carry would give the common prime. An endpoint residue zero forces the prime power into $a$ or $b$. An interior residue one forces it into $j-1$ or $n-j-1$. Consider

$$
U=(ab)^2(j-1)(n-j-1).
$$

At $t=1$ we get an endpoint and a one, at $t=2$ either an endpoint or two ones, and at $t=3$ at least an endpoint or a one. The three consecutive integers are pairwise coprime for even $n$. Hence [three_dvd](../Erdos699/RowAdjacent.lean) gives, for $i\ge4$ and even $n$,

$$
(n-1)^3(n-2)^2(n-3)\mid A^3B^2C\,U.
$$

Using $4ab\le q^2$ and $4(j-1)(n-j-1)\le(n-2)^2$ yields $64(n-1)^3(n-3)\le A^3B^2C q^4$. The first two offsets alone work for $i\ge3$, including odd $n$, and give $64(n-1)^3\le A^3B^2q^4$.

Suppose $4\mid n$ and every prime up to $i$ divides $n$. We can take $A=1,B=2,C=3^{v_3(n-3)}$. For any common divisor $g$ of $n,j$, the denominator $q=n/g$ now gives

$$
16(n-1)^3(n-3)g^4\le 3^{v_3(n-3)}n^4.
$$

At $q=n$, retaining the extra factor $24\mid(j(n-j))^2(j-1)(n-j-1)$ gives $729\mid n-3$ for $i\ge4$. The [lifting proof](../Erdos699/RowAdjacentLift.lean) combines this with the fourth-power inequality.

| Failure with the indicated row condition | Forced residue |
|---|---|
| $i=4$, $12\mid n$ | $n\equiv 3\cdot 2^{162}\pmod{729\cdot 2^{162}}$ |
| $i=5$, $60\mid n$ | $n\equiv 15\cdot 2^{139}\pmod{729\cdot 5\cdot 2^{139}}$ |
| $i=6$, $60\mid n$, $25\nmid n$ | Same residue as for $i=5$ |
| $i=6$, $60\mid n$, $25\mid n$ | $729\mid n-3$ still holds |

The finite part checks exponents only. Write $n=3ag$ where $a=2^e$ or $5\cdot2^e$, $e=v_2(n)$, and use the old slope lemma to deduce $g\mid j$. The last branch of the table is excluded from this step. If $e$ is below the claimed threshold, the two tables in Lean check $2\le e<162$ or $2\le e<139$. For each such $a$ a single inverse of $a$ modulo $3^{72}$ suffices. The initial congruence excludes $g=1$ and $g$ is coprime to 6. A lower bound $g\ge L$ gives $3^{k+1}\mid n-3$ whenever $3^k\le12L^4$, since $n\ge24$. Thus $ag\equiv1\pmod{3^k}$. Reading the inverse successively at $k=8,9,23,72$ gives

$$
g\ge5\ \Longrightarrow\ g\ge7\ \Longrightarrow\ g\ge301\ \Longrightarrow\ g\ge271826021\ \Longrightarrow\ g\ge 10^{18}.
$$

But the two-offset inequality gives $g^3\le3a$, a contradiction. No bound on $g$ or $n$ was assumed at the outset.

## 4. Charging only the missing prime powers

Let $P=\prod_{s<i}(n-s)^{m_s}$. A triangular witness $F$ satisfies $q^{m_s}\mid F$ whenever $j\equiv u$ and $n-j\equiv s-u$ modulo $q$, for $0\le u\le s<i$. For a prime $p$, choose an offset $t$ of maximal valuation $d=v_p(n-t)$. At every other offset,

$$
v_p(n-s)=\min(d,v_p(|s-t|)).
$$

Indeed, for each $r\le d$, divisibility by $p^r$ agrees for $n-s$ and $|s-t|$. Maximality rules out higher powers. The witness already contains at least

$$
b_p=\max_{0\le u\le s<i} m_s v_p(\gcd(n-s,j-u))
$$

copies of $p$. Under the failure hypothesis [triangle_dvd](../Erdos699/TriangleShift.lean) gives the exact divisibility statement

$$
P\mid F\prod_{p\le i}p^{\max(0,v_p(P)-b_p)}.
$$

Here the product in the correction runs over primes, including the boundary prime when $i$ is prime. This works for any positive column width. For the original [degree-40 polynomial](../Erdos699/EightPoly40.lean), including the same extra factors as before, $\sum m_s=90$ and $F\le2^{833}n^{62}$. The [resulting bound](../Erdos699/TriangleEight.lean) has the form $n^{28}\le2^B\prod_{p\in\{2,3,5,7\}}R_p^{m_{t_p}}$, where $R_p$ is the [remaining prime power](../Erdos699/EightResidualPeaks.lean) after accounting for the selected peak. The old uniform estimate allowed the full prime power at each peak and used $B=1708$. The new uniform bound is $B\le1150$.

| Placement of the four peaks | $B$ | $B$ if $t_3<j\bmod3$ |
|---|---:|---:|
| 2015 | 1009 | 995 |
| 5102 | 1044 | 1030 |
| 1025 | 1002 | 988 |

In the last column a shifted row contributes an extra $3^9\ge2^{14}$. These smaller constants preserve information about $j$. They do not exclude the three placements.

## What remains

The global row count leaves the 68 individual candidate placements intact. The two uniqueness results still allow at most 65 of them to occur simultaneously. The bound in Section 1 stops improving at a threshold of 116. The later [shorter interpolation argument](../Erdos699/EightExactBudget.lean) lowers this threshold for some groups. To eliminate a placement outright one could try to contradict its allowed residues for $j$ using the valuation formula of Section 4. The arguments here leave all five open indices unresolved.
