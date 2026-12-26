# 第九列的下界与剩余的 15 种位置组合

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

因此四个位置互异时至多有 $6\cdot4!=144$ 种排列。若出现重复，重复位置有三种选择，每种有 $4!/2=12$ 种排列。合计 180 种。下面继续排除其中 165 种。[等价化简](../Erdos699/Reduction.lean)只调用已证明的必要条件。

可用 NVIDIA GPU 运行 `python3 -B scripts/verify_nine_gpu.py` 独立复算六张插值表的系数正性和泰勒消失条件。Lean 内核直接验证证明所需的整数等式，无须 GPU。

## 从 180 种缩到 15 种

用 $q=(s_2,s_3,s_5,s_7)$ 记录位置，用 $x=(l_2,l_3,l_5,l_7)$ 记录指数。四个素数都可在达到最高幂的多个位置中任意选取。以下结论对每一种选法都成立。

| 证明步骤 | 本步排除 | 剩余 |
|---|---:|---:|
| [54 次插值表与 32 条两素数不等式](../Erdos699/NinePortfolio.lean) | 103 | [77](../Erdos699/NineRemaining.lean) |
| [12 条联合不等式](../Erdos699/NinePortfolioJoint.lean) | 23 | 54 |
| [截断前的余量与三素数不等式](../Erdos699/NineSharpCover.lean) | 10 | 44 |
| [54 次和 99 次插值表联合排除](../Erdos699/NineMultiCover.lean) | 16 | 28 |
| [按截断和分支](../Erdos699/NineBranchCover.lean) | 4 | 24 |
| [排除最后四种同位组合](../Erdos699/NineDistinct.lean) | 4 | 20 |
| [三素数公因子估计与 164 次插值表](../Erdos699/NinePermutation.lean) | 5 | 15 |

[54 次插值表](../Erdos699/NinePoly54.lean)使用 $m=(72,63,60,62,48,43,37,32,28)$。令 $w=(m(s_2),m(s_3),m(s_5),m(s_7))$。反例必须满足

$$
w\cdot x\ge L=181\cdot10^6-\sum_i w_i-\lfloor 5187/100\rfloor.
$$

若两素数同位，两者的指数和小于 $10^6$。第一步在每个分支中按这个上界修正加权和。如果所有分支都得到 $w\cdot x<L$，相应位置组合就被排除。

第二步使用形如 $\sum_i\min(a_i x_i,c_i)<C$ 的不等式。对于分支给出的逐项上界 $x\le A$，记 $e=\sum_i\min(a_i A_i,c_i)-(C-1)$。若 $e>0$，截断后的总和至少要减少 $e$。[非负线性组合](../Erdos699/NineCombine.lean)把这个约束转换成 $w\cdot x$ 的上界。[第三步](../Erdos699/NineSharp.lean)进一步计入 $a_i A_i$ 超过 $c_i$ 的部分。只有先消耗这段余量，减小 $x_i$ 才能让第 $i$ 个截断项下降。

### 一次估计同时使用三个素数

取 $a=s_3,b=s_7,c=s_2$。当 $a\ne c$ 时，令 $Y=|a-c|(n-b)$、$Z=|a-b|(n-c)$。[位置恒等式](../Erdos699/NineTriplePosition.lean)给出 $s\in\{0,1\}$ 使得 $X=Y-(-1)^s Z$ 是 $n-a$ 的整数倍。三个模数分别整除 $X,Y,Z$。在 $81=49+32$ 的帕德恒等式中，同一个正整数有两种表示。第一种提供 3 和 7 的幂，第二种提供 2 的幂。[整除下界](../Erdos699/NineTripleLower.lean)利用互素性合并三者，[解析上界](../Erdos699/NineTripleUpper.lean)用 $Y,Z\le8n$ 控制大小。当 $a=c$ 时，同位上界已经足够。

经过[整数换算](../Erdos699/NineTriple.lean)，对 $n\ge 2^{100000000}$ 有[两条界](../Erdos699/NineThreeRows.lean)

$$
\begin{aligned}
\min(l_3,853908)+\min(l_7,878873)+\min(l_2,655244)&<2372470,\\
\min(l_3,874984)+\min(l_7,904055)+\min(l_2,613392)&<2359600.
\end{aligned}
$$

第三步的排除树使用第二条。

## 两张插值表和截断和分支

[99 次插值表](../Erdos699/NinePoly99.lean)给出另一条下界，参数为 $E=289$、$B=9089$ 和 $m=(118,107,92,80,82,68,58,51,44)$。对同一组 $q$，两张插值表的下界都成立。在每个叶子上，[验证器](../Erdos699/NineMulti.lean)可以选取其中任一张得到矛盾。除了已有的约束，这两步还使用了 [34 条两素数界](../Erdos699/NineMoreEdges.lean)和 [16 条联合不等式](../Erdos699/NineMoreRows.lean)。当联合不等式要求位置满足等式时，验证器会先检查这个条件。

第四步用一棵共享的二叉树排除 16 种位置组合。第五步分别处理 $(0,1,0,2)$、$(1,0,3,2)$、$(1,2,3,0)$ 和 $(3,0,1,2)$。设当前上界为 $A$，并且 $r(x)=\sum_i\min(a_i x_i,c_i)<C$。若能找到 $B$ 使 $r(B)\ge C$，单调性说明至少一个坐标满足 $x_i<B_i$。因此[分支规则](../Erdos699/NineBranch.lean)对每个 $B_i>0$ 各产生一个子问题，把对应的 $A_i$ 改成 $\min(A_i,B_i-1)$。所有子问题都须通过验证。

对于单条不等式不足以排除的叶子，还可指定若干行及其非负整数倍数。[组合检查](../Erdos699/NineCombine.lean)将所需的下降量相加，并检验组合后的各坐标权重不超过目标权重的同一倍数。每个分支都保留原始的 $n,j$ 全称量词。

## 最高幂必须在不同位置

前五步后，24 种组合中有四种满足 $s_2=s_5$。这里使用恒等式 $(n-1)^2-n(n-2)=1$，并把同一项上的互素幂相乘。

* 对 $(0,2,0,1)$ 和 $(2,0,2,1)$，平方项承载 7 的幂，两个端点的乘积承载 2、3、5 的幂。利用 $2401=7^4$ 和 $2400=2^5\cdot3\cdot5^2$ 的[完整分解](../Erdos699/NineCoincident.lean)，四项权重为 $(1,1,1,2)$。
* 对 $(1,0,1,2)$ 和 $(1,2,1,0)$，2 和 5 的幂都能在平方项上计算两次，两个端点分别承载 3 和 7 的幂。由 $21=3\cdot7$、$20=2^2\cdot5$ 得到[权重 $(2,1,2,1)$ 的估计](../Erdos699/NineMiddle.lean)。

[四棵证明树](../Erdos699/NineDistinct.lean)验证了上述四种情形均不可能。剩下的 20 种中，有 18 种是 $0,1,2,3$ 的排列，另两种涉及位置 4。

## 从五个可能位置缩到四个

对 $81=32+49$ 的三素数估计，三个帕德式有共同因子 $L^k$。将它计入[整除下界](../Erdos699/NineTripleLower.lean)，并在[上界](../Erdos699/NineGainUpper.lean)里用已除去因子的整数估计。两边抵消 $L^k$ 后，[缩小的常数](../Erdos699/NineGain.lean)适用于所有所需的阶数和两种符号。[已选方向的证书](../Erdos699/NineGainRows.lean)与[不同尺度](../Erdos699/NineGainScale.lean)给出了新的截断和界。

[164 次插值表](../Erdos699/NinePoly164.lean)的参数为 $E=462$、$B=17878$ 及 $m=(190,169,148,126,130,108,92,81,70)$。表中 13695 个正整数系数存于[系数文件](../Erdos699/NinePoly164Data.lean)。[逐点验证](../Erdos699/NineCompact.lean)分八组进行，再合成统一的插值估计。GPU 可独立复算，Lean 内核不依赖外部计算结果。

[最后五棵树](../Erdos699/NinePermutation.lean)分别排除 $(2,0,4,1)$、$(4,0,2,1)$、$(3,2,1,0)$、$(0,2,1,3)$ 和 $(1,3,0,2)$。因此四个素数必须恰好占据前四项。这个结论适用于每一种最高幂位置的选法。若某个素数有两个可选位置，只更换该素数的位置会改变四个下标之和，但每个排列的和都是 6。因此[每个最高幂的位置唯一](../Erdos699/NineLocations.lean)。

余下 15 个排列的列表已在 Lean 中检验长度和无重复性。它们是反例的必要条件，是否能全部排除仍待证明。
