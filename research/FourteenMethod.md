# 第十四列的完整证明

[`Erdos699.column_fourteen`](../Erdos699/FourteenClosure.lean) 证明，对所有自然数 $n,j$，只要 $14<j\le n/2$，就有素数 $p\ge14$ 同时整除 $\binom n{14}$ 与 $\binom nj$。与已完成的其他列合并后，[`Erdos699.columns_ge_ten`](../Erdos699/Reduction.lean) 给出所有 $i\ge10$ 的原结论。

证明参考了 Plasma 的[有限段](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_14_finite)和[无穷段](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_14_numerical_tail)。本仓库重新选择分界、插值权重、辅助多项式和素数对估计。Lean 直接检查所用的整数证书，无须把外部数值估计作为假设。

## 有限段

设 $H=50\,000\,000$。对 $n<2^{8192}$，直接使用 [NineColumns](../Erdos699/NineColumns.lean)。对 $2^{8192}\le n<2^H$，用 [FourteenInitial](../Erdos699/FourteenInitial.lean) 拼合 60 个相接的区间 $[2^a,2^b)$。每个区间取 $t=\lfloor7a/12\rfloor$。

把六个素数分成两组 $(2,5,11)$ 和 $(3,7,13)$。对于素数 $p$，记 $P_p$ 为 $n,n-1,\ldots,n-13$ 中出现的最大 $p$ 幂。对同组的每一对，若两幂都超过 $2^t$，就能从整除关系和两位置至多相差 13，推出其中一个数至少为 $2^b$，与区间上界冲突。[取模计算](../Erdos699/FourteenSteps.lean)逐个检查 360 个模逆元以及相应的余数间距，[正确性引理](../Erdos699/FourteenSound.lean)将结果推广到每个完整区间。

每组至多有一个幂超过 $2^t$，所以

$$
\left(\prod_{p<14}P_p\right)^3\le n^6 2^{12t}\le n^{13}.
$$

这里及下文的 $p$ 只遍历素数。由 [NineCRT.of_total_bound](../Erdos699/NineColumns.lean) 的阶乘比较即可排除反例。

## 无穷段的插值下界

设 $n\ge2^H$，假设有反例。取 $x=j$、$y=n-j$。对每个素数 $p$ 选一个位置 $u_p\in\{0,\ldots,13\}$ 使 $P_p\mid n-u_p$。位置可以相同。使用下列权重，轴上未列出的位置取零。

$$
\begin{aligned}
m&=(74,72,68,66,61,58,58,52,46,42,38,34,31,28),\\
a&=(36,32,29,25,21,16,11,5).
\end{aligned}
$$

令 $A(z)=\prod_{s=0}^{13}(z-s)^{a_s}$，再取

$$
F=A(x)A(y)R(x-8,y-x).
$$

[系数表](../Erdos699/FourteenData.lean)中的 $R$ 次数至多 72，系数非负，常数项为正，系数和至多 $2^{703}$。因此即使 $2j=n$，仍有 $0<F\le2^{703}n^{422}$。这里 $422=2\cdot175+72$。

在 $s+t<14$ 的 105 个非负整数格点，要求 $R$ 在 $(s-8,t-s)$ 处的所有总次数小于 $\max(0,m_{s+t}-a_s-a_t)$ 的泰勒系数消失。[FourteenPlasma](../Erdos699/FourteenPlasma.lean) 用内核计算检查这 2,711 个条件。[FourteenJet](../Erdos699/FourteenJet.lean) 证明这些条件给出真正的整除性。若 $x\equiv s,y\equiv t\pmod q$，就有 $q^{m_{s+t}}\mid F$。

当 $p\ge14$ 且 $P_p>1$，二项式系数的数位判据和反例假设迫使 $x,y$ 模 $P_p$ 的最小非负余数之和恰好为 $u_p$。于是大素数在加权积中的贡献已由 $F$ 吸收。对其余素数，除最高幂所在位置外，其他位置的幂受位置差控制。[FourteenRamp](../Erdos699/FourteenRamp.lean) 将这些界合并，用到 $\operatorname{lcm}(1,\ldots,13)=360360$ 及 $\sum m_s=728$。得到

$$
n^{306}\le720720^{728}2^{703}\prod_{p<14}P_p^{m_{u_p}}
\le 2^{14870}\prod_{p<14}P_p^{m_{u_p}}.
$$

## 六个素数幂的上界

设 $d=10^6$，$L_p=\lceil\log_n(P_p^d)\rceil$。先有 $0\le L_p\le d$。用 [FourteenPair](../Erdos699/FourteenPair.lean) 的截断帕德比较，得到 [186 条约束](../Erdos699/FourteenEdges.lean)。每条都形如 $L_p\le u$ 或 $L_q\le v$。例如第一条为 $L_2\le751090$ 或 $L_7\le683831$。

每一条都有[对应的数值证明](../Erdos699/FourteenEdgeRows1.lean)和[公因子证明](../Erdos699/FourteenEdgeProof1.lean)。其中需要加强公因子的情形使用 22 组方向，合计 9,605 个有理频率。各表先检查有界范围内的取整跳点和分段上界，再由[统一的尾段不等式](../Erdos699/SevenFloorBridge.lean)覆盖全部剩余素数幂。[FourteenEdgeProof](../Erdos699/FourteenEdgeProof.lean) 将每条约束接到对应的素数对和门槛。

同一位置的素数幂互素，乘积整除 $n-u_p$。因此同一位置的 $L_p$ 之和至多 $d+6$。为了同时覆盖所有位置重合的情形，设 $g$ 是被占用的位置数，$r=\min(3,6-g)$。将当前六个上界降序记为 $b_1,\ldots,b_6$，总和为 $S$。前 $k$ 个位置的总量至多为

$$
\min\left(S,\ \min(k,r)(d+6)+
\sum_{j=1}^{\max(0,\min(k,6-r)-r)}b_j\right)
\qquad(1\le k\le6).
$$

[FourteenBox](../Erdos699/FourteenBox.lean) 证明这个估计并用分部求和结合非增权重 $m$。[FourteenTree](../Erdos699/FourteenTree.lean) 证明分支规则的正确性。[FourteenCover](../Erdos699/FourteenCover.lean) 在每次分支时分别检查两个子树，最终得到

$$
\sum_{p<14}m_{u_p}L_p\le305\,990\,000.
$$

## 矛盾

将下界升至 $d$ 次方，再用 $P_p^d\le n^{L_p}$，可得

$$
n^{10\,000}\le 2^{14870\cdot10^6}.
$$

但 $n\ge2^{50\,000\,000}$ 且 $50\,000\,000\cdot10\,000>14870\cdot10^6$。[FourteenFinish](../Erdos699/FourteenFinish.lean) 由此排除整个无穷段。两个区间在 $2^H$ 处无缝相接，等号归入无穷段。

## 复核

运行 `scripts/verify.sh` 可检查完整项目、定理类型和传递公理依赖。第十四列、所有 $i\ge10$ 和原命题分别报告状态。GPU 参与搜索和独立复算，Lean 证明不依赖设备或浮点运算。具备 NVIDIA 驱动时可另外运行

```bash
python3 -I -B scripts/verify_seven_gpu.py Erdos699/FourteenGcd*.lean
python3 -I -B scripts/verify_fourteen_gpu.py Erdos699
```
