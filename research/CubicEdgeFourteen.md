# 第三列靠近左端时的 $14/17$ 次幂界

取 $3<j\le n/2$，并假设 $\binom n3$ 和 $\binom nj$ 没有共同奇素因子。[主定理](../Erdos699/CubicEdgeFourteen.lean)给出
$$
 n^{14}<2^{290}j^{17},\qquad
 n\ge 2^{2048}\ \Longrightarrow\ n^{14}<2^{66}j^{17}.
$$
因此满足反向弱不等式的列都满足原命题。这里固定 $i=3$，只讨论左端。一般有理斜率的结果仍见[原有的 $9/11$ 次幂界](CubicSlopeNine.md)。

## 两张插值表

写 $D=n-1$、$M=n-2$。由 [i3_constraints](../Erdos699/CubicEdge.lean) 和 [i3_frontier](../Erdos699/CubicFrontier.lean) 知
$$
 D\mid 3j(j-1),\quad M\mid j(j-1)(j-2),\quad 2^{54}\mid n,\quad n>10^{20}.
$$

对正整数 $s,t$ 记 $d=s+t$。考虑整系数多项式 $F(n,j)=\sum c_{ik}n^ij^k$，要求 $k\ge1$、$17i+14k\le17d$。在 $(1,0),(1,1)$ 要求消失阶至少为 $s$，在 $(2,0),(2,1),(2,2)$ 要求消失阶至少为 $t$。对系数解齐次线性方程，选出下面两组整数解。

| 多项式 | $(s,t)$ | 非零项数 | 系数绝对值之和 | 权重为 $17d$ 的项 |
|---|---|---:|---:|---|
| [A](../Erdos699/CubicEdgeTableA.lean) | $(9,6)$ | 136 | 26527037160 | $9nj^{17}$ |
| [B](../Erdos699/CubicEdgeTableB.lean) | $(12,8)$ | 222 | 540425205609578 | $-6523848n^6j^{17}$ |

验证时直接展开这两个整数多项式。按 $D$ 展开时，$D^u$ 的系数含有因子 $(j(j-1))^{\max(s-u,0)}$。按 $M$ 展开时，$M^v$ 的系数含有 $(j(j-1)(j-2))^{\max(t-v,0)}$。两个展开式都由 Lean 的环运算检查。因此 $D^sM^t\mid3^sF(n,j)$。相关证明见[整除引理](../Erdos699/CubicEdgeIdentity.lean)、[表 A](../Erdos699/CubicEdgeEvalA.lean) 和[表 B](../Erdos699/CubicEdgeEvalB.lean)。

## 为什么至少有一个值非零

两表都可在整数多项式环中写成
$$
 F(n,j)=j(j-1)(R_F(j)+nQ_F(n,j)).
$$
先在整数中约去非零因子 $j(j-1)$。若两个值都为零，则 $R_A(j)$ 和 $R_B(j)$ 都被 $2^{20}$ 整除。[余数证明](../Erdos699/CubicEdgeResidue.lean)将所有整数分到 13 条等差数列，最大公差为 64。每条数列上至少有一个余因子的二进赋值严格小于 20。于是[两表不同时为零](../Erdos699/CubicEdgeNonzero.lean)。这里只使用 $2^{54}\mid n$ 的一部分。

## 大小估计

选取非零的 $F$。由 $n-1,n-2\ge n/2$、$s\le12,t\le8$ 及整除性，有 $n^d\le2^{40}|F|$。

当 $n\ge2^{2048}$ 时，若 $2^{65}j^{17}\le n^{14}$，每个权重严格小于 $17d$ 的单项式都满足
$$
 2^{120}n^ij^k\le n^d .
$$
这是因为取 17 次幂后，左侧的常数 $2^{2040}$ 至多为 $n$，且 $17i+14k+1\le17d$。权重恰为 $17d$ 的项有 $k=17$，故 $2^{120}n^ij^k\le2^{55}n^d$。所有系数的绝对值和小于 $2^{50}$，等权项的系数绝对值小于 $2^{23}$。从而
$$
 2^{120}|F|\le(2^{50}+2^{55}2^{23})n^d<2^{80}n^d,
$$
与下界矛盾。[高度估计](../Erdos699/CubicEdgeHeightSharp.lean)据此推出 $n^{14}<2^{66}j^{17}$。

当 $2^{212}\le n<2^{2048}$ 时，用 [i3_slope_nine_elevenths](../Erdos699/CubicFifths.lean) 的 $q=1,a=0$ 得 $n^9<2^{67}j^{11}$。取 17 次幂并再乘以 $n$，用 $2048+67\cdot17<290\cdot11$ 即得统一界。若 $n<2^{212}$，则用 $n^4<192j^5$，取 17 次幂再乘以 $n^2$ 即可。

## 独立复核

运行 `python3 -I -B scripts/verify_cubic_edge.py Erdos699` 可从 Lean 表中重算 417 个应当为零的泰勒系数、两组权重和全部余数覆盖。脚本只使用 Python 标准库。无穷范围的证明由 Lean 中的整除性、非零性与大小估计给出。
