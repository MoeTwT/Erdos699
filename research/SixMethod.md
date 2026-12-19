# 第 6、7、8 列的行号整除条件

本组结论沿用 [Plasma 用于第 4、5 列的固定斜率思想](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/indices_4_5_row_zero)，将斜率和相邻因子的限制扩至三个或四个小素数。所有结论都没有行号上界。

* 第 6 列的反例必须满足 $8\mid n$、$27\mid n$、$25\mid n$ 中至少一个条件。
* 第 7 列的反例必须满足 $4\mid n$、$9\mid n$、$25\mid n$ 中至少一个条件。
* 第 8 列的反例必须满足 $4\mid n$、$9\mid n$、$25\mid n$、$49\mid n$ 中至少一个条件。

## 第 6、7 列

否定相应的整除条件。分别取 $(e,f,g)=(2,2,1)$ 或 $(1,1,1)$，且 $B_6=1,B_7=7$。令

$$
q=B_i\,2^{e[2\mid n]}3^{f[3\mid n]}5^{g[5\mid n]}.
$$

反例的进位限制给出 $qj=an$，其中 $1\le a\le q/2$。在每个模 30 的余数类中，寻找 $1\le t<i$ 使 $n-t$ 与 30 互素。第 6 列中没有这种位置的余数类只有 7、29，此时 $q=1$ 已经排除。对其余斜率，必要条件为

$$
n-t\mid C,\qquad C=B_i\prod_{u=0}^t|at-qu|.
$$

## 第 8 列

若没有任何所列平方整除 $n$，则可取 $q=\gcd(n,210)$。已证的中点、三分点结论排除斜率 $1/2,1/3$。在其余斜率中，除了 $n\equiv10\pmod{210}$，总能找到 $1\le t<8$ 使 $n-t$ 与 210 互素，此时取 $B=1$。

在例外余数类中，若 $n\equiv1\pmod9$，取 $t=4$。这时 $2,3,5,7$ 在 $n-4$ 中的素数幂乘积为 6。否则取 $t=1$，相应乘积为 3。两种情况下 $n-t$ 都与 35 互素。上式继续成立，分别取 $B=6,3$。

## 因子对的分类

令 $M$ 为相应的模数 30、210 或 35。已知 $X=n-t$ 与 $M$ 互素，故可先将 $C$ 除以 $\gcd(C,M^{50})$。新常数仍记为 $C$，令 $r=X\bmod M$。因子对 $X,C/X$ 中至少有一个不超过 $\sqrt C$，且分别属于模 $M$ 的 $r,Cr^{-1}$ 两个余数类。因此每个常数只需枚举两个等差数列中的候选因子。

独立复算可运行 `python3 scripts/verify_six.py Erdos699` 和 `python3 scripts/verify_eight.py Erdos699`。它们检查斜率、模逆元、因子对、进位与 Lean 源码中使用的见证列表。

## 第 9、14 列与平方自由行

[RowHigh](../Erdos699/RowHigh.lean) 使用相同的分母约束。若所有 $p<i$ 在 $n$ 中的指数均不超过 $k$，则 $j/n$ 的既约分母整除 $Q=(\prod_{p<i}p)^k$。由 [Rational.bound](../Erdos699/Rational.lean) 得 $n-i<i!(Qi)^{w_i}$，其中 $w_9=8$ 且 $w_{14}=12$。分别取 $k=132,45$，两种上界都与 $n\ge2^{8192}$ 矛盾。

因此每个反例中都存在 $p<i$ 且 $p\le13$ 使得 $p^2\mid n$。若选出的 $p>7$，则有 $p^{46}\mid n$。配合已完整证明的其他列，得到所有平方自由行的原结论，见 [small_square_of_failure 和 squarefree_rows](../Erdos699/Reduction.lean)。
