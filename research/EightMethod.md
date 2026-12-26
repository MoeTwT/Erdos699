# 第八列的有限覆盖与四个素数的进位限制

**第八列仍未完全解决。** [等价化简](../Erdos699/EightReduction.lean)保留原来的素数下限 $p\ge8$。设 $8<j\le n/2$，记

$$
 G=\gcd\left(\binom n8,\binom nj\right),\qquad
 e_p=\max_{0\le t<8}v_p(n-t),\qquad P_p=p^{e_p},\qquad s_p=n\bmod P_p.
$$

以下用“反例”表示不存在所需公共素因子的数对 $(n,j)$。在反例中，$G$ 的素因子都属于 $S=\{2,3,5,7\}$。每个 $s_p$ 都小于 8，因为 $P_p$ 至少整除一个 $n-t$。

## 已排除的范围

[定理 `Erdos699.eight_initial`](../Erdos699/EightEarly.lean)对所有 $n<2^{100000000}$ 和所有合法的 $j$ 证明了原结论。它分三段。

* 对 $18\le n<2^{17}$，[2817 个区间](../Erdos699/EightEarlyShort.lean)由素数余数检验和直接的素数幂上界覆盖。$n<18$ 时不存在合法的 $j$。
* 对 $2^{17}\le n<2^{8192}$，[96 个区间](../Erdos699/EightEarlyIntervals.lean)用 1612 个模逆元和 5190 个树节点控制四个素数幂。若是反例，则[阶乘估计](../Erdos699/EightEarlyCompare.lean)给出 $2^{17} n^{19}<(P_2P_3P_5P_7)^8$。每个区间都证明了反向不等式。
* 对 $2^{8192}\le n<2^{100000000}$，复用第九列 92 个区间的对称约束，另用 65 个区间检查 12 对有序素数。各区间 $[2^a,2^b)$ 上的[有向检验](../Erdos699/EightEarlySteps.lean)用 $\lfloor17a/24\rfloor$ 与 $\lfloor11a/24\rfloor$ 作分界。[合并定理](../Erdos699/EightEarlySound.lean)允许两组区间端点不同。

可用 `python3 -I -B scripts/verify_eight_initial.py Erdos699` 独立复算前两段及两组大区间的衔接。安装 gmpy2 后增加 `--large` 可复算大区间的模逆元。Lean 本身检查全部区间，无需运行这个脚本。

## 对公因子本身的估计

[80 次多项式](../Erdos699/EightPoly80.lean)给出无条件估计

$$
                         n^{168}\le 2^{1905}G^{68}.
$$

它适用于每个合法数对，包括已经有大公共素因子的情形。设 $x=j, y=n-j$。插值变量取 $x-8,y-x$，所以表中非负系数与正的常数项保证在使用点不消失。取

$$
 m=(68,68,68,68,55,45,38,34),\qquad
 A=(34,29,22,13,0,0,0,0).
$$

在点 $(u,v)$，其中 $u+v<8$，核验表中多项式有至少 $(m_{u+v}-A_u-A_v)_+$ 阶消失。乘上 $\prod_{u=0}^7((x-u)(y-u))^{A_u}$ 得正整数 $F\le2^{320}n^{276}$。对于 $x\equiv u,y\equiv v\pmod q$ 有 $q^{m_{u+v}}\mid F$。

令 $V=\binom n8/G$。对 $q=p^{v_p(V)}>1$，[进位差引理](../Erdos699/Triangle.lean)保证存在上述 $u,v$，且 $q\mid n-u-v$。补上各行缺少的重数，得到

$$
 V^{68}\ \bigm|\ F\prod_{t=0}^7 (n-t)^{68-m_t}.
$$

这里额外次数为 100。用 $n^8\le 2^8\,8!\binom n8$，约去 $n^{276+100}$，剩下 $8\cdot68-376=168$ 次幂。[整除与大小证明](../Erdos699/EightInterpolation.lean)保留了 $V$ 在所有素数处的贡献。

## 任何反例都需要四个大素数幂

取 $d=10^6$，$L_p=\max(0,\lceil\log_n(P_p^d)\rceil-1)$。当 $n\ge2^{100000000}$ 时，[三素数上界](../Erdos699/EightTriple.lean)给出下表中间一列。最后一列记为 $T_p$。

| 去掉的素数 $p$ | 其余三个 $L_q$ 的和至多 | $T_p$ |
|---|---:|---:|
| 2 | 2372000 | 98580 |
| 3 | 2318000 | 152580 |
| 5 | 2425000 | 45580 |
| 7 | 2322000 | 148580 |

其中 $2,3,7$ 同时出现时还使用[第一组](../Erdos699/EightTripleA.lean)和[第二组](../Erdos699/EightTripleB.lean)联合帕德估计。两组分别将三个指数在 $(602400,1000000,901950)$ 和 $(653460,903890,1000000)$ 截断，截断和严格小于 $2388400$ 与 $2414100$。这些界先对九项成立，再缩短到八项。

记 $R_p=\prod_{q\in S\setminus\{p\}}P_q$。每个指数向上取整最多增加一单位，所以 $R_p^d\le n^{2470583-T_p}$。若 $n^{168}\le2^{4800}(Q R_p)^{68}$，则必有 $Q^d>n^{T_p}$。否则将不等式取 $d$ 次幂，再用 $2^{4800d}\le n^{48}$，得到矛盾，因为 $48+68\cdot2470583<168d$。

首先取 $Q=p^{v_p(G)}$。由 $v_q(G)\le e_q$，有 $G\le Q R_p$。结合上节的不等式，得到[对四个实际公因子分量的下界](../Erdos699/EightForcing.lean)

$$
                    (p^{v_p(G)})^d>n^{T_p}\qquad(p\in S).
$$

## 两侧列号都必须进位

若 $0\le a\le e_p$ 且 $j\bmod p^a\le s_p$，则取 $u=j\bmod p^a$ 和 $v=s_p-u$，有 $(p^a)^{m_{s_p}}\mid F$。把 $Q$ 换成 $p^{e_p-a}$，再用[加权乘积](../Erdos699/EightRamp.lean)可以只支付未覆盖的 $e_p-a$ 层。非峰位置的素数幂整除两个不同位置的差，每个位置的代价至多 $\operatorname{lcm}(1,\ldots,7)=420$。因为 $\sum m_t=444$ 且 $m_t\le68$，得到

$$
 n^{168}\le840^{444}2^{320}(Q R_p)^{68}\le 2^{4800}(Q R_p)^{68}.
$$

于是[同一换算](../Erdos699/EightLoss.lean)仍给出 $Q^d>n^{T_p}$。取逆否命题并交换 $j$ 与 $n-j$，便得到

$$
 (p^{e_p-a})^d\le n^{T_p}
 \quad\Longrightarrow\quad
 j\bmod p^a>s_p,\qquad(n-j)\bmod p^a>s_p.
$$

特别地，四个素数在完整峰值 $a=e_p$ 处均须进位。这个结论对位置和余因子都没有额外假设。可对照 Plasma 的[第八列进位限制](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/index_8_carry_constraint)，该文在指定构型还给出七进赋值的平方根界。这里没有推出那条平方根界。

## 位置与剩余问题

* [第七列的结论](../Erdos699/EightResidues.lean)迫使 $n\bmod49<7$。若 $j>9$，第九列还给出某个素数 $p\ge9$ 同时整除 $n-8$ 与 $\binom nj$。
* [位置 0 和 1](../Erdos699/EightFirst.lean)都必须出现。缺少 0 将有 $n\mid420j$，与有理斜率估计矛盾。缺少 1 时，[40 次表](../Erdos699/EightPoly40.lean)在所有剩余位置的权重至多为 9，故 $28000000\le 9\cdot3025000+36+17$，矛盾。
* [前七个位置中至少有三个不同位置](../Erdos699/EightEarlyPositions.lean)。因为 $\gcd(\binom n7,\binom nj)$ 整除这些位置上的 $n-t$ 的乘积，而七阶估计迫使它大于 $n^2$。若位置 7 出现，四个素数的位置必互异。

上述论证不调用[谱高度笔记](IndexEight.md)所依赖的外部定理。余下的任务是排除这些位置及进位条件可以同时成立的情形。
