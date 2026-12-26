# 第九列的下界与三个必要位置

[第九列的有限段](../Erdos699/NineInitial.lean)已覆盖所有 $9<j\le n/2$ 且 $n<2^{100000000}$ 的情形。[第十四列](FourteenMethod.md)已完整证明。以下第九列的无穷段只给出反例必须满足的条件。第九列的分析思路参考 Plasma 的[完整数学论证](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_9_complete)，本仓库独立选择分界、权重和数值证书。

## 两列共用的起始区间

入口为 `Erdos699.nine_fourteen_initial`。若 $i=9$ 或 $i=14$，$i<j\le n/2$ 且 $n<2^{8192}$，则有公共素因子 $p\ge i$。这个引理只用于起始区间。

短区间 $20\le n<32768$ 用 6258 组素数余数证书，同时覆盖 $9\le i\le14$。其后的 52 个区间共用 690 个精确模逆元和 6132 个树节点。令 $U_p$ 是整除 $n,n-1,\ldots,n-13$ 中一项的最大 $p$ 次幂，$L_i=\prod_{p<i} U_p$，乘积只取素数。模逆元排除两个大幂同时出现的情形。逐一合并各个分支，获得

$$
L_9^3\le n^8,\qquad L_{14}^3\le n^{13}.
$$

沿用 Open Math Agents 的阶乘比较，出处与 Apache-2.0 声明见源文件。对第 9 列，取 $K=6,m=10,A=21,D=27$，有 $8m<3D$。对第 14 列，取 $K=9,m=14,A=45,D=61$，有 $13m<3D$。两个严格次数比较都保留了有限段所需的常数界。

起始区间的独立复算命令为 `python3 -I -B scripts/verify_nine.py Erdos699`，仅依赖 Python 标准库。

## 第九列的 92 个后续区间

把 $[2^{8192},2^{100000000})$ 分成 92 个相接的 $[2^a,2^b)$。令 $t=\lfloor 5a/9\rfloor$。[六对模逆元检验](../Erdos699/NineSteps.lean)和[正确性证明](../Erdos699/NineLargeSound.lean)保证 $U_2,U_3,U_5,U_7$ 中至多有一个大于 $2^t$。于是 $L_9^3\le n^3 2^{9t}\le n^8$。将这个不等式代入前面的阶乘比较，即排除整个区间。每个区间都由 Lean 检验两端和区间内通用的不等式。

## 无穷段的位置约束

对 $p\in\{2,3,5,7\}$，令 $P_p$ 为整除 $n,n-1,\ldots,n-8$ 中某一项的最大 $p$ 幂。选取任意 $s_p<9$ 满足 $P_p\mid n-s_p$。以下整数用百万分之一作单位。

$$
d=10^6,\qquad l_p=\max(0,\lceil\log_n(P_p^d)\rceil-1),\qquad
X_t=\sum_{s_p=t}l_p,\qquad S=\sum_p l_p.
$$

同一位置上的素数幂互素，乘积整除对应的 $n-t$。[同位上界](../Erdos699/NineJointCapacity.lean)给出 $X_t<d$。[32 个帕德估计](../Erdos699/NineEnvelopeRows.lean)控制四个素数在更长区间 $n,\ldots,n-13$ 上的最高幂。[分支证明](../Erdos699/NineEnvelope.lean)在每个节点检验两条分支，用区间包含关系推出 $S\le3025000$。

若原结论失败，[插值比较](../Erdos699/NineJet.lean)给出 $n^E\le2^B\prod_p P_p^{m(s_p)}$。由于 $2^{10^8}\le n$，[整数换算](../Erdos699/NineWeight.lean)可写成

$$
Ed\le\sum_p m(s_p)(l_p+1)+\lfloor B/100\rfloor.
$$

下表用 $M=\max_s m(s)$。最后一列给出 $\sum_p m(s_p)l_p$ 的上界。额外的 $\sum_p m(s_p)$ 至多是 $4M$。

| 证书 | $E$ | $B$ | $M$ | 上界 |
|---|---:|---:|---:|---|
| [次数 6](../Erdos699/NinePoly6N0.lean) | 7 | 313 | 14 | $2S+12X_0$ |
| [次数 14](../Erdos699/NinePoly14N1.lean) | 26 | 861 | 16 | $8S+X_0+8X_1$ |
| [次数 81](../Erdos699/NinePoly81N2.lean) | 77 | 3792 | 50 | $25S+X_0+25X_2$ |

[逐项代入](../Erdos699/NinePosition.lean)得到 $X_0\ge79160$、$X_1\ge99991$ 和 $X_2\ge14991$。故三个位置各有至少一个素数，每个位置至多有两个。对 $t=0,1,2$，[nine_prime_powers](../Erdos699/NineRestrictions.lean) 分别给出 $b_t=39580,49996,7496$，并证明存在素数 $p<9$ 及自然数 $k$，使

$$
p^k\mid n-t,\qquad n^{b_t}\le (p^k)^{1000000}.
$$

因此四个位置互异时至多有 $6\cdot4!=144$ 种排列。若出现重复，重复位置有三种选择，每种有 $4!/2=12$ 种排列。合计 180 种。这一计数说明剩余工作量，未排除这 180 种排列。[等价化简](../Erdos699/Reduction.lean)只调用已证明的必要条件。

可用 NVIDIA GPU 运行 `python3 -B scripts/verify_nine_gpu.py` 独立复算三张插值表的系数正性和泰勒消失条件。Lean 内核直接验证证明所需的整数等式，无须 GPU。
