# 第 4、5 列的行号整除条件

[Plasma 的固定斜率论证](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/indices_4_5_row_zero) 给出第 4 列反例需满足 $4\mid n$ 或 $9\mid n$，第 5 列反例需满足 $8\mid n$ 或 $9\mid n$。这里沿用这一思路，扩大斜率与因子对的检查范围，得到无行号上界的加强结论。

* `Erdos699.Row.four` 证明第 4 列的反例必须满足 $32\mid n$ 或 $81\mid n$。
* `Erdos699.Row.five` 证明第 5 列的反例必须满足 $16\mid n$ 或 $27\mid n$。

设 $B_4=1,B_5=5$，分别取 $(e,f)=(4,3),(3,2)$。若 $2^{e+1}\nmid n$ 且 $3^{f+1}\nmid n$，令

$$
q=B_i\,2^{e[2\mid n]}3^{f[3\mid n]}.
$$

对每个 $p^k\mid n$ 且 $p\ge i,\ p^k>i$，反例假设与 Kummer 判据迫使 $p^k\mid j$。其余素数幂均整除 $q$，故 $qj=an$，其中 $1\le a\le q/2$。这里无须将分数约简。按 $n\bmod 6$ 为 $0,1,2,3,4,5$，依次取 $t=1,2,1,2,3,4$。当 $i=4$ 且余数为 5 时，$q=1$，不存在这样的 $a$。其他情形均有 $t<i$ 且 $\gcd(n-t,6)=1$。

对 $p^k\mid n-t$ 且 $p^k>i$，若 $p\ge i$，则 $j\bmod p^k$ 落在 $0,\ldots,t$ 中。结合斜率等式，对某个 $r\le t$ 有 $p^k\mid at-qr$。因此

$$
n-t\mid C,\qquad C=B_i\prod_{r=0}^t|at-qr|.
$$

Lean 逐个验证这些常数为正，并枚举 $d\le\sqrt C$ 的因子对 $(d,C/d)$。项目已有结论排除 $j\le12i$。其余相容的 $n,j$ 由同一素数在两个二项式中的进位直接排除。第 4 列共检查 245 个斜率及余数组合和 3016 对因子，8 组相容下标需要进位验证。第 5 列相应为 246 个组合、6131 对因子和 24 组下标。

运行 `python3 -I -B scripts/verify_row.py Erdos699` 可独立复算整数证书。脚本不参与 Lean 证明。

## 同时使用三个相邻偏移

后续的[相邻三项证明](../Erdos699/RowAdjacent.lean)用一个乘积同时容纳 $n-1,n-2,n-3$ 的大素数幂。在 $4\mid n$ 且不超过 $i$ 的素数都整除 $n$ 的行族中，$i\ge3$ 的反例必须满足 $16(n-1)^3\le q^4$。当 $i\ge4$ 时还可证明 $729\mid n-3$。

[迭代提升](../Erdos699/RowAdjacentLift.lean)把 $n$ 写成 $3ag$，其中 $g\mid j$。从 $g$ 的下界推出 $n-3$ 被更高的 3 的幂整除，再从 $ag\equiv1\pmod{3^k}$ 提高 $g$ 的下界。有限表只检验了 2 的指数，$g$ 和 $n$ 没有预设上限。

* 第 4 列若 $12\mid n$，则反例必须满足 $n\equiv 3\cdot2^{162}\pmod{729\cdot2^{162}}$。
* 第 5、6 列若 $60\mid n$，则反例必须满足 $n\equiv 15\cdot2^{139}\pmod{729\cdot5\cdot2^{139}}$，或属于第 6 列且 $25\mid n$。后一种情形仍须满足 $729\mid n-3$。

详见[三个偏移的推导](TransferMethods.md#3-using-three-offsets-together)。这些结论补充了最初的行号筛选，尚未覆盖第 4、5、6 列的全部行号。
