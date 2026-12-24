# 第七列只剩两组位置

对 $7<j\le n/2$，若 $G=\gcd(\binom n7,\binom nj)$ 没有素因子 $p\ge7$，则必有 $n\ge 2^{524288}$。在 $n,n-1,\ldots,n-6$ 中取最大的 $2,3,5$ 的幂，分别记为 $P_2,P_3,P_5$，令 $P_p\mid n-t_p$。这三个位置唯一，且
$$
(t_2,t_3,t_5)=(n\bmod8,n\bmod9,n\bmod25),\qquad
\{t_2,t_3,t_5\}=\{0,1,2\}\ \text{或}\ \{0,1,3\}.
$$
两组各有六种排列，仍待排除。[第七列的等价命题](../Erdos699/SevenReduction.lean) 和[全题的等价归约](../Erdos699/Reduction.lean) 均保留原来的素数门槛。

## 行号的限制

* 在模 $1800$ 下，只可能有 $153,352,425,776,928,1026,1251,1377,1425,1450,1675,1776$ 这十二个余数。
* 对任意 $k\ge3$ 且 $5^{3k}\le n$，三个余数 $n\bmod 2^k,n\bmod 3^k,n\bmod 5^k$ 仍为原来的三个位置。特别地，$k=75000$ 对所有候选行都成立。因此模 $30^{75000}$ 的余数至多有十二个。见 [SevenResidues](../Erdos699/SevenResidues.lean)。
* 若两行 $n<m$ 都在第七列有反例，且 $n\equiv m\pmod{1800}$，则 $n^{17}<(m-n)^{12}$。对任意自然数 $N$，$[N,N^2]$ 中至多有 **24 个**可能的反例行号。对任意自然数 $t$，在 $n<2^{524288\cdot 2^t}$ 内至多有 $24t$ 个。这里按行号计数，同一行的多个 $j$ 只计一次。见 [SevenGap](../Erdos699/SevenGap.lean) 和 [SevenSpacing](../Erdos699/SevenSpacing.lean)。

## 有限段

[SevenInitial](../Erdos699/SevenInitial.lean) 覆盖全部 $n<2^{524288}$。最小合法行号是 16。在 $[16,65536)$ 中有 2326 个短区间，其中 267 个直接约束素数幂。其余部分分成 107 个区间，使用 765 个模逆元和 1903 个树节点。每个模逆元在 Lean 中从小初值逐步提升，最终还要直接检查乘积的余数。

具体地，若 $A\mid n-u$、$B\mid n-v$ 且 $Az\equiv1\pmod B$，便有 $(n-u)/A\equiv(v-u)z\pmod B$。检查 $-6\le v-u\le6$ 得到在每个区间不可能同时达到的两个幂次。合并分支给出 $2P_2P_3P_5\le n^2$，再用 $K=4,m=6$ 的[阶乘比较](../Erdos699/SevenCompare.lean) 得到矛盾。该比较采用 Open Math Agents 的引理，原始声明与许可见源文件。

## 无穷段

### 三个素数各自的下界

[SevenConics](../Erdos699/SevenConics.lean) 把[第七列笔记](SevenSpectral.md)中的三个二次因子用在 $V=\binom n7/G$ 上。令 $x=j,y=n-j$。在 $s,t\ge0, s+t\le6$ 的 28 个整数点上，三组直线和三个二次式的消失重数都至少为 22，总次数为 108。由两个二项式系数的进位比较得到
$$
4^{34}V^{22}\le18n^{108},\qquad n^{23}<2^{105}G^{11}\quad(n\ge256).
$$
第二个不等式使用 $n^7\le5475\binom n7$。这两个不等式本身不需要反例假设。

下文设 $n\ge 2^{524288}$ 且第七列有反例。此时 $G=\prod_{p=2,3,5}p^{v_p(G)}$，每个 $p^{v_p(G)}$ 都整除 $P_p$。令 $a_p=\lceil\log_n(P_p^{2400})\rceil$。复用[第十列的 Padé 估计](TenMethod.md)，对任意两个不同的小素数有 $a_p+a_q\le4189$。若第三个素数在 $G$ 中的幂不超过 $n^{1/3}$，则 $G^{2400}\le n^{4989}$，与上式矛盾。因此三个幂各自都大于 $n^{1/3}$。又因 $P_2P_3P_5\ge G>n^2$，任意两幂的乘积大于 $n$，它们不能同时整除同一项。见 [SevenFactors](../Erdos699/SevenFactors.lean)。

### 排除位置之和大于四的情形

[斜坡比较](../Erdos699/SevenRamp.lean) 使用 $8-t$ 的权重。对 $p=7$，分母 $7!$ 可能消掉第一层，单独为此保留 $7^8$ 的代价。比较结果为
$$
n^{15}\le 2^{300}\prod_p P_p^{8-t_p},\qquad
35998\le\sum_p (8-t_p)a_p .
$$
若三个互异位置之和至少为 6，[两两估计和排序](../Erdos699/SevenPositions.lean) 给出的上界仅为 35862。

位置之和为 5 时，只剩以下两行。对每个位置组构造一个次数为 $D$ 的辅助多项式，按 $x+y=t$ 取共同的消失重数下界 $m_t$。令 $M=\sum_t m_t$，$W=\sum_p m_{t_p}a_p$。

| 位置 | $D$ | $(m_0,\ldots,m_6)$ | 必需的 $W\ge2400(M-D)-24$ | 已证 $W$ 上界 |
|---|---:|---|---:|---:|
| $0,1,4$ | 350 | $116,104,108,87,58,58,46$ | 544776 | 544364 |
| $0,2,3$ | 64 | $24,27,16,12,10,10,8$ | 103176 | 102536 |

[多项式定义与整除性](../Erdos699/SevenWeighted.lean) 对 28 个点逐个检验。第二行有一个可能变号的因子 $n^2+9n-10xy-10$。当 $t_5$ 为 2 或 3 时用模 5 排除零值，否则 $t_2$ 为 2 或 3，可用模 8 排除零值。[通用比较](../Erdos699/SevenWeightBound.lean) 把常数代价吸收到 24 个指数单位中。[加权上界](../Erdos699/SevenWeightCaps.lean) 包含每一行的六种排列。[SevenFour](../Erdos699/SevenFour.lean) 由此得到 $t_2+t_3+t_5\le4$。[SevenPatterns](../Erdos699/SevenPatterns.lean) 将之化成开头的两个集合。

### 行距

对两行取三个素数幂逐项的较小值。相同的余数三元组保证这三个较小值都整除行号之差，互素性保证它们的乘积也整除该差。至少有两个较小值来自同一行 $r$。由 $r^{25}<(P_2P_3P_5)^{12}$ 及各幂不超过 $r$，这两个值的乘积的 12 次方大于 $r^{13}$。余下那个值的 12 次方大于 $n^4$，其中 $n$ 是两行中较小的行号。相乘即得 $n^{17}<(m-n)^{12}$。

因为 $17^2>2\cdot12^2$，在 $[N,N^2]$ 上按 $n^{12}\le N^{17}$ 分为两段，每段每种余数三元组至多出现一次。两段合计至多 24 行。

## 复核与限度

可分别运行以下独立复算。Lean 证明不依赖脚本的输出。

```sh
python3 -I -B scripts/verify_seven.py Erdos699
python3 -I -B scripts/verify_seven_weights.py Erdos699
python3 -I -B scripts/verify_seven_barrier.py
```

[公开的第七列计算辅助证明](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete) 另有联合余因子估计与大规模数值证书。这里的 Lean 证明没有假设其计算正确，也没有使用谱高度预印本。[方法限制](SevenBarrier.md) 解释了为什么在目前十个两两估计下，仅提高多项式次数仍会遇到困难。该说明中的 Bézout 论证未在 Lean 中形式化。
