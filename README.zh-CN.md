# Erdős 第 699 题的 Lean 研究

[English](README.md) · **简体中文**

**原命题尚未证明，也没有找到反例。** 工作流通过表示仓库内已完成的证明通过编译和公理审计。运行摘要会单独报告原命题的状态。

对于任意自然数 $1\le i<j\le n/2$，是否总有素数 $p\ge i$ 同时整除 $\binom ni$ 和 $\binom nj$？

[上游原文](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/699.lean) 的主命题完整保存在 [Target.lean](Erdos699/Target.lean) 的 `Erdos699.Statement` 中。它是一个命题定义，没有被当作假设使用。上游另列的严格加强版允许有限个例外，要求 $p>i$。

**已证明几乎所有行满足原命题。** 对 $N\ge 2^{5125}$，至多有 $20N^{1/5}$ 行可能存在违规下标。当 $N\ge 2^{5256}$，还得到指数更小的上界 $150016N^{7/36}$。当 $N\ge2^{5301}$ 时，上界为 $15855616N^{11/57}$。当 $N\ge 2^{5304}$ 时，六点行列式给出 $1472064N^{5/26}$。以上结论同时覆盖所有 $i,j$，详见 [Density.lean](Erdos699/Density.lean)。

**对行号还有一个统一结论。** 若 $4,9,25,49$ 都不整除 $n$，那么这一行的全部合法下标都满足原命题。这也覆盖了所有平方自由行。见 [`of_no_small_square`](Erdos699/Reduction.lean)。

**[另一条整行判据](Erdos699/OffsetTwoRows.lean)。** 若素数 $p\ge7$ 的幂 $P=p^e$ 整除 $n-2$，且 $P^2\ge2(n-2)$、$\gcd(n-1,210)=1$，则这一行的所有合法下标都满足原命题。例如 $n=210cP+2$ 且 $420c\le P$ 时总能应用。若 $p=7$，只需 $\gcd(n-1,30)=1$。见[推导和放宽条件](research/IntermediateResults.md#7-two-adjacent-integers-can-settle-a-whole-row)。

**第七列已证明。** 对任意 $7<j\le n/2$，存在素数 $p\ge7$ 同时整除 $\binom n7$ 和 $\binom nj$。定理 [`Erdos699.Seven.column_seven`](Erdos699/SevenClosure.lean) 没有行号上限。详见[第七列的证明](research/SevenMethod.md)。

**第十四列已证明。** [`Erdos699.column_fourteen`](Erdos699/FourteenClosure.lean) 覆盖任意 $14<j\le n/2$。结合其他列的证明，[`Erdos699.columns_ge_ten`](Erdos699/Reduction.lean) 对所有 $i\ge10$ 成立。详见[第十四列的证明](research/FourteenMethod.md)。

**第九列已证明。** [`Erdos699.column_nine`](Erdos699/NineClosure.lean) 覆盖任意 $9<j\le n/2$。反例的最高幂位置只有 [0312](Erdos699/NineLocations.lean) 一种可能，[最后一棵证明树](Erdos699/NineCase0312.lean)排除了这一排列。[由此得到](Erdos699/Reduction.lean)所有 $i\ge9$ 的结论。详见[推导过程](research/NineMethod.md)。

**第八列仍未解决。** 对全部 $i\ge7$，反例只可能出现在 $i=8$。即使行号没有上限，也至多有 [3,857 个反例行](Erdos699/EightSpanTotal.lean)和 [127,283 个反例三元组](Erdos699/EightJointTotal.lean)。[有限段定理](Erdos699/EightEarly.lean)覆盖 $n<2^{100000000}$。目前还不知道最后一个可能的反例行有多大。

**第八列又排除了 6210、7021 和 1340。** 若 $n$ 模 $9\,261\,000$ 等于 $6\,545\,126$、$5\,516\,127$ 或 $927\,129$，则全部合法的 $i\ge7$ 满足原命题。排除前两种排列后就能得到[末位判据](Erdos699/EightOrders74.lean)。只要 $8,9,25,49$ 中至少一个整除 $n-7$，结论就成立。详见[6210 和 7021 的证明](research/EightMethod.md#排除-6210-和-7021)及 [1340 的三极点估计](research/EightMethod.md#排除-1340)。

**2061 和 2071 均已排除。** 若 $n$ 模 $9\,261\,000$ 的余数是 $7\,729\,506$ 或 $468\,882$，则任意 $7\le i<j\le n/2$ 都满足原题结论。[2061 的证明](Erdos699/EightOrder2061.lean)比较了同一个非零有理行列式的上下界，[2071 的证明](Erdos699/EightOrder2071.lean)用 125 次插值多项式与进位约束推出矛盾。两者均覆盖整条等差数列。详见[四极点估计](research/EightMethod.md#排除-2061)和[2071 的推导](research/EightMethod.md#排除-2071)。

**唯一有位置重合的排列 2110 已排除。** 反例中，$2,3,5,7$ 的最高幂在 $n,n-1,\ldots,n-7$ 中必须落在四个不同的位置。对 2110，[加权乘积下界](Erdos699/EightSignedPeaks.lean)与[两个符号的高度上界](Erdos699/EightCyclicClosure.lean)矛盾。证明使用了 [OpenAI 的循环高度不等式及其移植版](vendor/CyclicHeight/README.md)，完整源码随项目构建。

**新增的三极点估计排除了 [0431](Erdos699/EightOrd0431.lean)、[0341](Erdos699/EightOrd0341.lean)、[0143](Erdos699/EightOrd0143.lean)。** 对应的行号模 $9\,261\,000$ 的余数分别为 $3\,872\,128$、$2\,442\,504$、$928\,504$。每个结论都适用于全部合法的 $i\ge7$，没有行号上限。见[插值下界与行列式上界](research/EightMethod.md#排除-0431)。

**[0413 已排除](Erdos699/EightNext25Finish.lean)。** 若 $n\equiv 5\,217\,376\pmod{9\,261\,000}$，所有合法的 $i\ge7$ 都满足原命题。将新表投影到小模数后，只要 [$n$ 除以 63 或 105 余 31](Erdos699/EightOrders69.lean)，同一结论也成立。此前的[三个小模数条件](Erdos699/EightOrders70.lean)仍然适用。

**[0162 已排除](Erdos699/EightOrd0162.lean)。** 这覆盖 $n\equiv2\,256\,256\pmod{9\,261\,000}$ 的所有行。由[剩余排列的共同限制](Erdos699/EightOrders68.lean)，只要 $n\bmod125\ge6$、$n\bmod25=6$ 或 $n\bmod45=1$ 有一项成立，所有合法的 $i\ge7$ 都满足原命题。见[两组插值界如何配合](research/EightMethod.md#排除-0162)。

**第八列的 68 种候选排列中，至多 64 种能同时出现反例。** [五类联合唯一性](Erdos699/EightSpanCrossUnique.lean)把下面两组联系起来。五类合计至多有一个反例行，这一行至多有 12 个失败的第二下标 $j$。

* [0612 和 0216](Erdos699/EightOrdTwo.lean) 合计至多有一个反例行。两类对应 $n$ 模 $9\,261\,000$ 的余数 $143\,376$ 和 $6\,376\,376$。
* [2015、5102 和 1025](Erdos699/EightThreeClasses.lean) 合计也至多有一个反例行，至少两类整类成立。三个余数依次为 $8\,419\,626$、$5\,303\,125$、$1\,377$。这三类和 0216 的潜在反例行都[至少为 $2^{1100000000}$](Erdos699/EightHeightLarge.lean)。

[五份 64 项表中至少有一份覆盖所有反例行](Erdos699/EightOrders64.lean)。目前还不能指定删去哪四项。对 $3\le k\le1500000$，任意连续 $210^k$ 个行号中至多有 64 个反例行、1,448 个反例三元组。若 $n<2^{100000000\cdot2^t}$，令 $K=\lceil(137t+8)/100\rceil$，则至多有 $63K+1$ 个反例行、$1436K+12$ 个反例三元组。详见[五类的联合证明](research/EightMethod.md#五种排列合计至多一个反例行)。

[同一行的筛法](Erdos699/EightJointColumns.lean)给出每行至多 82 个失败的 $j$。其中 [5102、2015、1025](Erdos699/EightSplitCaps.lean) 分别至多有 9、11、12 个。若同一行有两个失败下标 $j<k$，则有 [$(k-j)^{1000000}>n^{338127}$](Erdos699/EightJointGap.lean) 和 [$k^9>n\gcd(j,k)^9$](Erdos699/EightJointRaysGCD.lean)。

**[旧证明中可复用的中间结论](research/IntermediateResults.md)** 覆盖剩下的五列。第 3 列可以[同时限制行号的奇因子和下标中的 2 的幂](Erdos699/CubicMixedPart.lean)。第 4、5 列若有反例，须满足 [$n-2\le B_i(|3j-n|+1)^3$](Erdos699/ShiftedSlope.lean)，其中 $B_4=1$、$B_5=5$。第 6 列在 $n\ge2^{100000000}$ 时须满足 [$4^{150000}6^{25000}n^{94237}<(4j-5)^{150000}$](Erdos699/SixProjectedEdge.lean)。

第 8 列的旧证明里有 143 条只依赖行号大小的成对估计。合并后，质数 2 和 5 对应的指数和上界从 1,581,666 降为 1,545,400，直接[排除 12 个指数分组](Erdos699/ProjectedCells.lean)。再利用[保持分组的平移](Erdos699/CenteredLevels.lean)，反例行总上界从 4,425 降至 4,211。[复用 125 次插值约束](Erdos699/EightSpanCount.lean)后降至 4,102，再[分别估计前三个泰勒系数](Erdos699/EightSpanTotal.lean)得到 3,857。另一方面，[混合乘积定理](Erdos699/MixedFactors.lean)证明了同一批大质数如何分布在两端二项式系数的乘积中。

**[已解决下标的证明工具索引](research/SolvedColumns.md)** 按数学作用整理了 18 类方法，并给出 7 组进一步推导。把第 9 列用在相邻两行，便可证明第 8 列若有反例，$n+1$ 和 $n-8$ 必须各有一个至少为 11 的质因子，且这两个质因子不同。因此当 $n+1$ 的质因子都不超过 7 时，第 8 列成立。[重新分配插值阶数](Erdos699/ExactOrders.lean)并[改进各坐标下界](Erdos699/EightWindowCaps.lean)后，当时 354 组的反例行总上界从 4,746 降至 4,425。最新的 4,211 行上界只需 342 组。

一个可以省去重复搜索的例子见[第 9 列方法在第 8 列的应用](Erdos699/CappedCombination.lean)。两个坐标各有一百万种取值。给定原来的 12 条不等式后，任意非负整数权重的线性组合都只需比较三个固定点就能求得最大值。这三个点满足该组不等式，还不能由此断定存在对应的反例行。

**[首批整理的四种方法](research/TransferMethods.md)。** 把 2061 用过的插值阶数分配推广到任意有限集，早期 354 组的总上界从 5,854 降至 4,746。固定排列时，给每行赋予 26 或 27 的权重，在 $t=10$ 的例子中把上界从 1,073 降至 884。相邻三项的整除关系还给出[第 4、5、6 列的必要条件](Erdos699/RowAdjacentLift.lean)。第 4 列若 $12\mid n$，反例必须满足 $2^{162}\mid n$。第 5、6 列若 $60\mid n$，则须有 $2^{139}\mid n$，但第 6 列还允许 $25\mid n$ 这一分支。三种情况下都必须有 $729\mid n-3$。

**[平行线一阶矩](Erdos699/JetParallel.lean)** 排除了先前通过直线和圆锥曲线数值检验的 66 次不可约因子候选。[改进的 3、5 两素数估计](Erdos699/EightPeakBoundary.lean)还排除了之前的两个替代向量。对两组新测试向量，在给定的亏格和直线条件下，5102 所选超额因子的次数上界分别为 80 和 175。详见[新向量和证明](research/EightMethod.md#从素数个数到余数点个数)。三种排列仍然开放。

**[有限插值与任意次数的界](research/jet_cover/README.md)。** 在第八列的三角形中，任意特征零域上的非零二元多项式在 36 个格点的消失重数之和都不超过次数的 8 倍。对后来已被排除的历史测试向量 $(0.72,0.71,0.72,0.72)$，[Lean 证明](Erdos699/JetOptimum.lean)该直线覆盖模型的最优系数在 2015、1025 下为 $68057/67200$，在 5102 下为 $679547/672000$。两者都严格大于 1，且用 13 条直线就能达到。改用高阶插值后，把系数降至 1 的结论仍依赖 Lean 外的两项矩阵计算。三种排列是否存在反例仍未确定。

每种排列的四个位置均小于 7，第三位小于 6，位置 0、1 必须出现，2 和 3 至少出现一个，2 和 4 也至少出现一个。若 $8,27,125,343$ 都不整除 $n-2$，每段连续 $210^k$ 行中的反例行至多有 4 个。若还满足 $8\mid n$，则不存在反例。详见[证明过程和剩余问题](research/EightMethod.md)。

**若 $n-7$ 至多含一个大于 7 的不同素因子，则所有合法的 $i\ge7$ 成立。** 这个[固定位置的结论](Erdos699/EightLastPrimes.lean)包括 $n-7$ 为任意素数幂的情形，允许任意次幂的 $2,3,5,7$ 作为附加因子。

**还有两个直接的整除检验。** 下标 $i\ge7$ 的反例必须同时满足 $\gcd(n-7,\binom nj)\mid420$ 和 $n-7\mid420\gcd(\binom j8,\binom{n-j}8)$。任一检验失败，就能用 [`last_divisor_ge_seven`](Erdos699/EightLastDivisor.lean) 证明这一对 $n,j$ 的全部合法列 $i\ge7$。

**若 $j$ 或 $n-j$ 是素数幂，所有合法的 $i\ge7$ 都成立。** 这对任意行号有效。更一般地，以下任一条件都足够。

* $j$ 或 $n-j$ [至多含一个不同的、至少为 11 的素因子](Erdos699/EightEndpointFactors.lean)。这里允许任意次幂的 $2,3,5,7$。
* $\gcd(n,j)$ 的[所有素因子都小于 8](Erdos699/EightRowFactors.lean)，包括互素的情形。
* $n,n-1,\ldots,n-7$ 中[至少一个数的所有素因子都小于 8](Erdos699/EightIntervalFactors.lean)。
* $\binom n8$ 或 $\gcd(\binom j8,\binom{n-j}8)$ 所含的[不同大素因子少于 15 个](Erdos699/EightMarkTests.lean)。大素因子指至少为 11 的素因子。对 2015、1025，门槛提高到 [23 个](Erdos699/EightBalancePrime.lean)，对 5102 则提高到 [27 个](Erdos699/EightTwentySeven5102.lean)。
* 对某个 $0\le K\le1\,963\,023$，$\binom n8$ 除以它与 $210^K$ 的最大公因数后，[不同素因子少于 19 个](Erdos699/EightTotalFactors.lean)。对 2015、1025，门槛提高到 [27 个](Erdos699/EightBalancePrime.lean)，对 5102 则提高到 [31 个](Erdos699/EightTwentySeven5102.lean)，并且 $K$ 的上限提高到 $92\,899\,998$。取 $K=0$ 即可直接检验 $\binom n8$。
* 对某个 $0\le t<8$、素数 $p$ 和自然数 $e$，[$n-t\mid210^{1499999}p^e$](Erdos699/EightStripped.lean)。

更强的检验是把每个大素因子 $p\mid\binom n8$ 记成 $(n\bmod p,j\bmod p)$，重复点只数一次。反例至少要有 [15 个不同点](Erdos699/EightMixedMarks.lean)，2015、1025 至少要有 [23 个](Erdos699/EightBalanceConclusion.lean)，5102 至少要有 [27 个](Erdos699/EightTwentySeven5102.lean)。当 $a+b=7$ 时，每个 $\binom ja\binom{n-j}b$ 与 $\binom n8$ 至少要有 14 个不同的公共大素因子，2015、1025 至少要有 22 个，5102 至少要有 26 个。

对 5102、2015、1025，令 $g=\gcd(n-t,j-s)$。至少 23 个点满足 $g^{1000000}>n^{1997}$。[四次插值](research/EightMethod.md#单个候选点的四次插值限制)证明其中至少 14 个点在第 $3,4,6,7$ 行，任意两个不同网格点确定的直线外至少有 15 个点。[五次多项式消元](research/EightMethod.md#用两条五次曲线排除-19-个强标记)排除了恰好 19 个强标记的情形，对 $n,j$ 没有设置上界。

若恰有 20 个强标记，就会有一条[不可约五次曲线](Erdos699/EightQuintUnique.lean)经过它们和候选点 $(n,j)$。曲线在四个自由行上都必须分解出五个根，重根按重数计算。[插值与八条直线的重数上界](research/EightMethod.md#用四个自由行排除-20-个强标记)排除了全部可能的根组。

若恰有 21 个强标记，候选点必须落在一条次数为 6 至 9 的曲线上。[多点接触和交点检验](research/EightMethod.md#用多点接触排除-21-个强标记)排除了全部四种次数。[5102 的结论](Erdos699/EightWideConclusion.lean)也适用于 2015 和 1025。

[按点分配消失重数](research/EightMethod.md#排除恰好-22-个强标记)又排除了三种排列中恰好 22 个强标记的情形。对于 5102，[两条交数不等式](research/EightMethod.md#用交数排除-5102-的-23-个强标记)还排除了恰好 23 个强标记。[20 次插值与 49 组重数检验](research/EightMethod.md#排除-5102-的-24-个强标记)又排除了恰好 24 个强标记。对于 5102，四个自由行合计有[至少 17 个强标记](Erdos699/EightSeventeenFree.lean)。[每个自由行至少有四个](Erdos699/EightAllFour.lean)，因此第 3 行的四个位置都是强标记。该结论对强标记总数没有限制。

对于 5102，无论标记数是多少，[总次数至多 21、系数绝对值至多 $2^{3848}$](research/EightMethod.md#5102-的-21-次非零性) 的非零二元整系数多项式都不能在候选点 $(n,j)$ 取零值。[按行分配重数并沿两个方向投影](research/EightMethod.md#排除-5102-的-25-个强标记)，排除了恰有 25 个强标记的全部 76 种行计数。[逐行排除三标记](research/EightMethod.md#5102-的每个自由行至少有四个强标记)用到了次数至多 27 的曲线。5102 有至少 27 个强标记的情形，以及 2015、1025 有至少 23 个强标记的情形仍待解决。

在 5102 中，[四行联合检验](research/EightMethod.md#排除恰好-26-个强标记)排除了恰好 26 个强标记时的最后一种行计数。恰好 27 个时[只剩三种行计数](research/EightMethod.md#27-个强标记时的三种行计数)，即 12245256、12245265 和 12345255。[第 7 行的端点限制](research/EightMethod.md#第-7-行的端点限制)又排除了 12345255 中两个互为镜像的布局。[第 5 行与第 7 行的联合限制](research/EightMethod.md#第-5-行与第-7-行的联合限制)同时适用于 12245265 和 12345255。无论总数如何，第 1 行和第 4 行的所有位置都是强标记，第 2 行和第 5 行各至少有两个，第 6 行和第 7 行合计至少有十个。第 6 行的 2、3、4 三个位置[必为强标记](research/EightMethod.md#5102-两侧列号的-7-进赋值界)。

[整行乘积与帕斯卡递推](research/EightMethod.md#整行乘积与帕斯卡递推)在所有位置都是强标记时仍然适用。在 5102 中，第 4 行和第 7 行所有格点的最大公因数乘积满足 $G_7(n-4)=24G_4(n-7)$。

[5102 的高位判据](research/EightMethod.md#5102-的高位判据)适用于所有布局。将 $(n-3)/2$ 分解成各个素数的完整幂 $q$，把满足 $n\not\equiv q+3\pmod{q^2}$ 的那些 $q$ 相乘得到 $B$。若存在自然数 $c$ 满足 $B\le2^{119}c$ 且 $c^{9000000}\le n^{6249735}$，[四峰估计](Erdos699/EightPascalBaseUnits.lean)证明这一行的每个 $8<j\le n/2$ 都有原题要求的公共素因子。

任何剩余反例都必须在[指定的 14 格](research/EightMethod.md#5102-的高位分裂与四峰估计)中出现足够多的高位分裂 $d=u+(d-u)$，满足 $0<u<d$ 且 $2u\ne d$。将每个缺失层只计一次，[两列联合估计](Erdos699/EightLiftPaired.lean)给出 $M^{11000000}>n^{495842}$。这项限制和[第二个整行判据](Erdos699/EightLiftJoint76.lean)尚未完全排除 5102。

[双方向插值](research/EightMethod.md#5102-的双方向插值)证明，5102 的任何反例都必须在第 5 行以外有一个固定强标记。在该格任选两对 $1\le d\le1024$、$0\le u\le1024$ 的方向 $(d,u)$，剩余乘积都满足 $M_{ts}^{44000000}>n^{89841}$。[只用行号的判据](Erdos699/EightTangentTwo.lean)允许每个偏移任选至多两个素数，扣去它们的高位数字保证的层数。

[十四格约分判据](research/EightMethod.md#5102-的十四格约分判据)将一个新限制定位在 14 个活跃格内。对格内每个完整素数幂 $q$，写 $n\bmod q^2=dq+t$、$j\bmod q^2=uq+s$。若 5102 有反例，必有一个活跃强标记出现约分分母大于 $2^{40}$ 的 $u/d$，或至少三种不同的 $u/d$。[Lean 证明](Erdos699/EightFocusSlopes.lean)允许任意多个素数对应同一分数。

[三方向判据](research/EightMethod.md#5102-的三方向判据)给出另一条限制。在指定的 21 格中，至少一个强标记有超过 $2^{40}$ 的约分分母，或至少四种不同的约分斜率。两次选出的强标记可能不同，5102 仍未完全排除。

[另一组 12 格](research/EightMethod.md#5102-的两个不同强标记与素因子计数)与 14 个活跃格互不重叠，因而能确定两个不同的强标记。结合三方向判据，[Lean 证明](Erdos699/EightOuterAlternative.lean)给出新的必要条件。指定的 26 格中有强标记出现大于 $2^{40}$ 的约分分母，或 $\binom n8$ 至少有 36 个不同素因子。无条件下界仍为 31。

进一步得到[只依赖于行号的判据](research/EightMethod.md#5102-的单个素数幂与双素数幂行判据)。若反例的 $\binom n8$ 有少于 36 个不同素因子，其中必有素数 $p>8$，令 $q=\max_{0\le t<8}p^{v_p(n-t)}$，则 $q^{1000000}>n^{1633}$ 且 $2^{40}<\lfloor(n\bmod q^2)/q\rfloor<q$。若不同素因子少于 33 个，则必有[两个不同素数](Erdos699/EightSparseAlternative.lean)满足上述条件。

任意六个格点都可以改用完整消失条件，由此证明[至少七个不同强标记](research/EightMethod.md#5102-的七个不同强标记)满足统一的双方向下界。记 $C$ 为 $\binom n8$ 的不同素因子个数，$N_k$ 为其中满足 $p>8$、$\lfloor(n\bmod q^2)/q\rfloor>2^{40}$ 和 $q^{1000000}>n^k$ 的个数。[加权行判据](Erdos699/EightAdaptRow.lean)给出 $C+N_{1036}+N_{2073}\ge45$。若 $C=31$，则 $N_{2073}\ge7$。若 $N_{1036}=0$，则 $C\ge46$。5102 仍未完全排除。

[偏移 3 的跨素数同余](research/EightMethod.md#5102-偏移三的跨素数同余)不要求数字块有固定上限。令 $m=(n-3)/2$，$r=\omega(m)$。对 $p\mid m$，令 $q_p=p^{v_p(m)}$，$d_p=\lfloor(n\bmod q_p^2)/q_p\rfloor$。若 $D$ 是这些数字块的任意正公倍数，就必有某个 $p$ 满足 $q_pd_p\le2rD$。若所有数字块相同，反例[必须同时满足](Erdos699/EightBlockConstant.lean) $r\ge12$ 和 $C\ge39$。

对 5102，系数绝对值不超过 $2^{3848}$ 的非零整系数多项式已有[总次数至多 27 的非消失结论](research/EightMethod.md#5102-的-27-次界)。除了四个必有强标记，[第 7 行的 2 和 5 至少有一个是强标记](Erdos699/EightJetStrongFlankSeven.lean)。已排除[行计数 $(1,2,1,4,5,2,7,4)$](Erdos699/EightJetExclude74.lean) 和[另外两个布局](Erdos699/EightJetExcludeC.lean)。

对 5102，另有[同一个整数](Erdos699/EightSoloPrimeWindow.lean) $d>n^2$，它整除 $\binom n8$，与 $\binom nj$ 互素，且对每一个 $4\le k\le87\,308\,240$ 同时整除 $\binom n{j-k}$ 和 $\binom n{j+k}$。三种排列都尚未完全排除。

[六条 JSP-000569 搜索结果的核查](research/RepositoryReview.md#jsp-000569-与-erdős-699)还引出了[适用于所有下标的素数幂判据](Erdos699/PrimePowerWindow.lean)。若 $p$ 为素数，$0\le b<e$，$j<p^{b+1}$ 且 $n\bmod p^e<i$，则两个系数都有因子 $p^{e-b}$。只要 $p\ge i$ 即可用作原题的见证，即使 $p\le j$ 也成立。

对所有 $8<j\le n/2$，[80 次插值](Erdos699/EightPoly80.lean)给出 $n^{168}\le2^{1905}\gcd(\binom n8,\binom nj)^{68}$。任何反例都必须满足[四种进位及位置条件](Erdos699/EightReduction.lean)。

对任意 $0\le a\le b$、$b>0$，若 $b\le n^{0.133980}$ 且 $|bj-an|\le n^{0.633980}$，则[有理近似定理](Erdos699/EightKrawtchoukDen.lean)给出第八列所需的公共素因子。另有[适用于更大分母的区域](Erdos699/EightTwistDen.lean)，允许 $b$ 和 $|bj-an|$ 同时达到 $n^{0.230210}$。[高位数位限制](Erdos699/EightHighDigits.lean)对每个整除 $\binom n8$ 的素数 $p\ge 8$ 及每个不超过 $n$ 的幂 $p^e$，同时限制 $n$ 除以该幂的商与余数。结合第七列和第九列以上的证明，可取[同一个行号门槛](Erdos699/EightUniform.lean)覆盖全部 $i\ge 7$，但门槛的数值尚不明确。

## Nekocafe 定理

取 $r\ge 2$ 个两两互素且大于 1 的整数作底数，乘积记作 $M$，正整数 $A$ 与 $M$ 互素。把 $AM$ 分别写成这些进制，观察从右往左第二位。若共有 $k$ 种数字，最大值为 $H$，则最小底数满足 $Q<ArH^{k-1}$。相同的数字无论出现几次，都只计一种。[Lean 证明](Erdos699/Nekocafe.lean)还给出了更强的上界。

当 $A=2$ 且有三个底数时，[无穷构造](Erdos699/NekoSharp.lean)证明 $Q/H^2$ 能任意接近 6，甚至可以同时满足 5102 的行同余。[对 5102 的应用](Erdos699/EightNekocafe.lean)给出反例必须满足的条件。构造没有给出让第 699 题失败的第二下标。

## 剩余范围

[等价化简 `reduction_le_eight`](Erdos699/Reduction.lean) 把主命题限制到 $i\in\{3,4,5,6,8\}$、$12i<j$、$j+1<\lfloor n/2\rfloor$、$n\le j^2$ 且满足额外算术条件的三元组。还须满足 $3j+2<n$ 或 $n+i+1<3j$。一般的 $n$ 仍然没有上界。这些必要条件不能保证存在反例。

## 已经通过 Lean 的结果

以下记 $G=\gcd(\binom ni,\binom nj)$。反例指满足下标条件却没有大于等于 $i$ 的公共素因子的三元组。

| 结果 | 代码 |
|---|---|
| $i\ge35$ 的全部合法三元组 | [OmaThirtyFive](Erdos699/OmaThirtyFive.lean)、[OmaWindow](Erdos699/OmaWindow.lean) 和 [OmaDigits](Erdos699/OmaDigits.lean) |
| $i=7$ 的全部合法三元组 | [总定理](Erdos699/SevenClosure.lean)、[最后一个排列](Erdos699/SevenOrder021.lean)和[分步说明](research/SevenMethod.md) |
| $i=14$ 的全部合法三元组 | [总定理](Erdos699/FourteenClosure.lean)、[插值证书](Erdos699/FourteenPlasma.lean)、[无穷段覆盖](Erdos699/FourteenCover.lean)和[分步说明](research/FourteenMethod.md) |
| $i=9,14$ 的反例均有素数 $p<i$，分别满足 $p^{133}\mid n$ 或 $p^{46}\mid n$ | [RowHigh](Erdos699/RowHigh.lean) |
| $i=9$ 的全部合法三元组 | [区间下界](Erdos699/NineLargeHeight.lean)、[最后一个位置组合](Erdos699/NineCase0312.lean) 和 [总定理](Erdos699/NineClosure.lean) |
| $i=4$ 的反例必须有 $32\mid n$ 或 $81\mid n$。$i=5$ 的反例必须有 $16\mid n$ 或 $27\mid n$ | [RowPowers](Erdos699/RowPowers.lean) 和 [证明过程](research/RowMethod.md) |
| $i=6$ 的反例必须有 $8,27,25$ 中至少一个整除 $n$。$i=7$ 时对应 $4,9,25$，$i=8$ 时对应 $4,9,25,49$ | [RowSixPowers](Erdos699/RowSixPowers.lean)、[RowEightPowers](Erdos699/RowEightPowers.lean) 和 [证明过程](research/SixMethod.md) |
| $n\ge2^{1024}$ 时，$i=4,5,6,7,8,9,14$ 分别有对反例中 $j$ 的幂次下界，其中 $i=14$ 要求 $n^8<j^9$ | [EdgePowers](Erdos699/EdgePowers.lean) 和 [七个界](research/EdgeMethod.md) |
| $i=10$ 的全部合法三元组 | [TenColumn](Erdos699/TenColumn.lean)、[TenRamp](Erdos699/TenRamp.lean)、[TenHigh](Erdos699/TenHigh.lean) 和 [证明过程](research/TenMethod.md) |
| $i=12,15$ 的全部合法三元组，另有 $i=14, n<16384$ | [SlotColumns](Erdos699/SlotColumns.lean)、[SlotEarly](Erdos699/SlotEarly.lean) 和 [SlotHigh](Erdos699/SlotHigh.lean) |
| $i=11,13$ 和 $16\le i\le25$ 的全部合法三元组，另有 $11\le i\le25, n<8192$ | [AsymColumns](Erdos699/AsymColumns.lean)、[AsymEarly](Erdos699/AsymEarly.lean) 和 [AsymTail](Erdos699/AsymTail.lean) |
| $i=23,26,32$ 的全部合法三元组 | [SharpColumns](Erdos699/SharpColumns.lean)、[中段](Erdos699/SharpIntervals.lean) 和[无穷段](Erdos699/SharpTail.lean) |
| $i=27,30,33$ 的全部合法三元组 | [PadeColumns](Erdos699/PadeColumns.lean)、[中段](Erdos699/PadeIntervals.lean) 和[无穷段](Erdos699/PadeTail.lean) |
| $i=28,31,34$ 的全部合法三元组，以及 $21\le i\le34, n<8192$ | [Critical](Erdos699/Critical.lean)、[PowerSieve](Erdos699/PowerSieve.lean)、[ClippedGain](Erdos699/ClippedGain.lean) 和 [ShortColumns](Erdos699/ShortColumns.lean) |
| $i=29$ 的全部合法三元组，以及 $29\le i\le34, n<18000$ | [Column29](Erdos699/Column29.lean) |
| $j\le12i$ 的全部合法三元组 | [OmaBand](Erdos699/OmaBand.lean) |
| $n-2\le3j\le n+i+1$，包括 $j=\lfloor n/3\rfloor$ | [Third](Erdos699/Third.lean) |
| 任意既约分数 $0\le a/q\le1$，$q\ge2$，若 $\lvert qj-an\rvert\le D$，则在 $n\ge34+34!(D+34q)^{22}$ 时成立 | [Rational](Erdos699/Rational.lean) |
| 对所有 $i$，$j=\lfloor n/2\rfloor$ 或 $j=\lfloor n/2\rfloor-1$ 时成立 | [Middle](Erdos699/Middle.lean) |
| 三阶反例中，$n$ 与两个二项式有共同因子 $2^a$，且 $a\ge53$，$24144n^3<27(2^a)^4$。若 $2^t\mid j$，则 $a\ge t+45$，$2^{t+53}\mid n$ 且 $2^{2t+45}\mid n$ | [直接的公共素因子判据](Erdos699/CubicCommonPower.lean) 和[推导与对照](research/RepositoryReview.md) |
| $i=3$，$P$ 为素数幂。若 $n=cP+1$ 且 $P\ge c^2$，或 $n=2cP+2$ 且 $P>4c$，则整行成立。另有奇因子判据 | [RowComparison](Erdos699/RowComparison.lean)，与 Martini 的 [RowFamilies](https://github.com/rolottr/erdos-699-binomial-gcd/blob/v0.5.0/RowFamilies.lean) 对比见 [Audit](Audit.lean) |
| $i=4$，$P$ 是底数至少为 5 的正指数素数幂，$0\le t<4$。若 $n=2P+t$ 或 $3P+t$，则整行成立。距离估计从 $n-3\le(\lvert3j-n\rvert+6)^4$ 改进到 $n-2\le(\lvert3j-n\rvert+1)^3$ | [整行证明](Erdos699/QuarticRows.lean)、[早期距离估计](Erdos699/ThirdTransfer.lean)和[三次界](Erdos699/ShiftedSlope.lean) |
| $i=9$ 的反例必须满足 $n-4\le4(\lvert3j-n\rvert+8)^5$。对 $J=j,n-j$ 都有 $n-5\mid\binom J6$ 和 $(n-5)(n-7)\mid\binom J8$ | [NineTransfers](Erdos699/NineTransfers.lean) 和[推导](research/NineMethod.md) |
| $i=3$ 的反例中，令 $g=\gcd(n,j)$，则 $24144g^4<27n$，每个奇因子 $u\mid n$ 都满足 $24144u^4<27n$。若 $2^t\mid j$，则 $80(2^t)^6u^3<81n$ | [判别式界](Erdos699/CubicHessianFloor.lean)、[二进赋值](Erdos699/CubicOrderBoundary.lean) 和[证明过程](research/CubicShifted.md) |
| $i=3$ 的反例中，$B=\gcd((n-2)/2,j-1)\ge41$。若 $B$ 为素数幂且 $2Bj(n-j)=(n-1)(n-2)$，则 $B^7<n$ | [CubicLabelLarge](Erdos699/CubicLabelLarge.lean)、[CubicMiddlePower](Erdos699/CubicMiddlePower.lean) 和 [数位提升](research/CubicMiddle.md) |
| 三阶反例的移位商 $V/Y$ 不可能是有理数的立方。$D=\gcd(n,j^2-1)$ 满足 $80D^3<243n$，若 $3\nmid n-1$ 则 $16D^3<3n$ | [非立方证明](Erdos699/CubicShiftedCube.lean) 和[公因数界](Erdos699/CubicShiftedBound.lean) |
| 令 $D=\gcd(n,j^2-1)$，三阶反例必须有 $4DB^2<3n$。若 $3\nmid n-1$ 则 $4DB^2<n$。若 $2Bj(n-j)=(n-1)(n-2)$ 则每个素数幂 $P\mid B$ 都满足 $P^5<n+4B^4$ | [CubicLabelGCD](Erdos699/CubicLabelGCD.lean) 和 [CubicLabelFifth](Erdos699/CubicLabelFifth.lean) |
| 三阶反例中 $R=9j^4\bmod(2n)$ 满足 $0<8R<9n$，且 $R$ 等于一个显式多项式模 $(n/2)^2$ 的余数 | [余数恒等式](Erdos699/CubicFourthRemainder.lean) 和[模平方条件](Erdos699/CubicRowResidue.lean) |
| 在三阶反例中，令 $g=\gcd(n,j)$。存在正整数 $H,X,C,t,D$ 满足 $n=2gH$、$X^3=CH^2+3t^2$、$D^2=CX+9t^2$、$XD=3t^2g+CH$ 及 $X^2<DH$ | [联立平方条件](Erdos699/CubicSquarePair.lean) 和[连分数收敛分数](Erdos699/CubicSharpResidue.lean) |
| 三阶反例的归一化判别式 $e\ge1509$，奇部至少为 $127$，且 $e$ 必有大于 $3$ 的素因子。若 $g=\gcd(n,j)\equiv2\pmod4$ 则 $e\ge3969$ | [判别式约化](Erdos699/CubicDyadicLower.lean) 和[综合结论](Erdos699/CubicHessianFloor.lean) |
| 三阶反例排除了所有 $2^h3^s$，还排除 11 族 $E\cdot4^k p^r u^6$，其中 $r>0$、$\gcd(u,6)=1$。一般的 $2^h3^s u^6$ 受到额外的三次同余限制 | [证明和参数表](research/CubicMarked.md)、[指数下降](Erdos699/CubicNoSmooth.lean)、[六次幂](Erdos699/CubicSixthContent.lean) |
| 三阶反例中，任取 $T=2^t\mid j$ 和奇因子 $u\mid n$。若 $9\mid n-1$ 则 $16T^6u^3<3n$。若 $3\mid n$ 且 $3\nmid j$ 则 $272T^6u^3<81n$ | [模八和模九的联立条件](Erdos699/CubicOrderResidue.lean)、[移位商](Erdos699/CubicShiftedResidue.lean) |
| 对所有 $k\ge0$ 排除 $e=E\cdot4^k$，其中 $E\in\{229,316,469,568,837,961\}$。当 $E=229$ 时还能再乘任意 $5^r$，$r\ge0$ | [单位分解与全指数筛选](research/CubicUnits.md)、[第一组](Erdos699/CubicDyadicFamilies.lean)、[第二组](Erdos699/CubicMoreFamilies.lean)、[568 族](Erdos699/CubicU568Family.lean) 和[两个指数的证明](Erdos699/CubicFiveTwist.lean) |
| 若 $e=2^h p^s w^6$，其中 $p>3$ 为素数，$w$ 与 6 互素，则 $p\ge29$ 且 $6\nmid s$。若 $s$ 为奇数，还有 $p\ge71$。对特定平方类还可限制平方因子的素因数 | [单素数条件](Erdos699/CubicHessianOnePrime.lean)、[平方类的素因数](Erdos699/CubicHessianSupport.lean)、[素数平方类](Erdos699/CubicHessianOddClass.lean) 和[推导](research/CubicHessianClasses.md) |
| 三阶判别式可消去与 6 互素的六次幂及满足惰性条件的平方。若 $e=z^2$ 则 $z$ 有因子 $r=u^2+27v^2\ge31$，其中 $u,v>0$ | [CubicHessianMinimum](Erdos699/CubicHessianMinimum.lean)、[CubicHessianCore](Erdos699/CubicHessianCore.lean) 和 [证明过程](research/CubicHessianFurther.md) |
| $i=3$ 的反例中，对每个 $D\mid n$ 和自然数 $z$，有 $D^3\le27648(\lvert j-zD\rvert+2)^6n$ | [CubicSlopeConics](Erdos699/CubicSlopeConics.lean) 和 [CubicSlopeGCD](Erdos699/CubicSlopeGCD.lean) |
| $i=3$ 的反例中，令 $g=\gcd(n,j)$，则 $1232g^4<27n$。每个奇因子 $u\mid n$ 还满足 $6272u^4<27n$ | [CubicThreeQ](Erdos699/CubicThreeQ.lean)、[CubicStrong](Erdos699/CubicStrong.lean)、[CubicTwist](Erdos699/CubicTwist.lean)、[CubicStrongBound](Erdos699/CubicStrongBound.lean) 和 [证明过程](research/CubicLattice.md) |
| $i=3$ 的反例给出一条整系数椭圆曲线，判别式含有高次二幂，且 $0<2^{19}c_6^2<c_4^3$ | [CubicConductor](Erdos699/CubicConductor.lean)。[另附的导子与曲线表分析](research/CubicConductor.md) 使用外部结果，未计入 Lean 结论 |
| $i=3$ 的反例中，若 $1\le q$、$2a\le q$ 且 $n\ge2^{212}q^{60}$，则 $n^4<2^{64}q\lvert qj-an\rvert^5$。若 $n\ge2^{307}$，则 $n^9<2^{67}\lvert3j-n\rvert^{11}$ | [CubicSlope](Erdos699/CubicSlope.lean) 和 [CubicThreeSlope](Erdos699/CubicThreeSlope.lean) |
| $i=3$ 的反例中，对任意 $q\ge1, 2a\le q$，当 $n\ge 2^{212}q^{60}$ 时有 $n^9<2^{67}q\lvert qj-an\rvert^{11}$ | [CubicFifths](Erdos699/CubicFifths.lean)、[CubicSlopeNine](Erdos699/CubicSlopeNine.lean) 和 [证明过程](research/CubicSlopeNine.md) |
| $i=3$ 的反例中，若 $q$ 偶、$a$ 奇、$2a\le q$ 且 $n\ge2^{151}q^{60}$，则 $n^9<2^{53}q\lvert qj-an\rvert^{11}$ | [CubicEvenSlope](Erdos699/CubicEvenSlope.lean) 和 [证明过程](research/CubicEvenSlope.md) |
| $i=3$ 的任何反例均满足 $n^{14}<2^{290}j^{17}$。若 $n\ge2^{2048}$，还满足 $n^{14}<2^{66}j^{17}$ | [左端界](Erdos699/CubicEdgeFourteen.lean) 和[两张插值表](research/CubicEdgeFourteen.md) |
| $i=3$ 时，同一行的两个反例列 $j<k$ 必须满足 $n^8<(k-j)^{15}$。因此长度不超过 $n^{8/15}$ 的区间内至多有一个反例列 | [间距证明](Erdos699/CubicColumnGap.lean) 和[推导](research/CubicColumnGap.md) |
| $i=3$ 时，前 $2^{36k}$ 行中至多 $1171\cdot2^{7k}-1170$ 行可能有反例 | [CubicCover](Erdos699/CubicCover.lean)、[CubicInterpolation](Erdos699/CubicInterpolation.lean)、[CubicDifference](Erdos699/CubicDifference.lean) 和 [CubicFew](Erdos699/CubicFew.lean) |
| $i=3$ 时，前 $2^{5k}$ 行中至多 $9\cdot2^k-8$ 行可能有反例 | [CubicCount](Erdos699/CubicCount.lean) |
| $i=3$，$n=X^2$ 或 $2X^2$，且 $X-1,X+1$ 中至少一个是素数幂时成立 | [SquareNeighbors](Erdos699/SquareNeighbors.lean) 和[证明过程](research/SquareNeighbors.md) |
| $i=3$ 的反例中，奇因子 $u\mid n$、素数幂 $P\mid n-1$、素数幂 $Q\mid(n-2)/2$ 满足 $27u^2P^6<4n^4$ 且 $Q^2<2n$ | [CubicNeighbors](Erdos699/CubicNeighbors.lean) |
| $i=3$ 的反例要求 $(n-2)/2$ 至少有三个不同的素因子，余数 $0,1,2$ 各有一个对应的素因子 | [CubicGroups](Erdos699/CubicGroups.lean) |
| $i=1,2$ 或 $j^2<n$ 时原命题成立 | [Small](Erdos699/Small.lean) 和 [LeeBasic](Erdos699/LeeBasic.lean) |
| 若没有公共素因子 $p>i$，则每个 $2k\le i$ 都满足 $\binom nk\le n^{2\pi(i)}$ | [Split](Erdos699/Split.lean) |
| 存在统一的 $I$，当 $i\ge I$ 时，对任意合法 $n,j$ 均有公共素因子 $p>i$ | [LargeIndex](Erdos699/LargeIndex.lean) 和 [Linear](Erdos699/Linear.lean) |
| 若 $i\ge122$，令 $k=\lfloor i/2\rfloor$，严格结论的反例必有 $n\le n^{k-2\pi(i)}\le k^k$。此范围内只有有限多个可能的反例行 | [IndexBound](Erdos699/IndexBound.lean) |
| 当 $i=3$ 时，原命题的反例必有 $4\mid n$、$2j<n$、$(n-1)^2(n-2)^2<81j^5$ 和 $(n-1)^3(n-2)^2<1331(n-2j)^6$ | [CubicEdge](Erdos699/CubicEdge.lean) 和 [CubicCenter](Erdos699/CubicCenter.lean) |
| $i=3$ 的反例必须满足 $2^{54}\mid n$ 且 $n>10^{20}$ | [CubicLarge](Erdos699/CubicLarge.lean)、[CubicScaled](Erdos699/CubicScaled.lean)、[CubicGapSieve](Erdos699/CubicGapSieve.lean) 和 [CubicFrontier](Erdos699/CubicFrontier.lean) |
| 若 $i=3$ 存在反例，则对 $1\le q,\ 0\le 2a\le q,\ 2^{18}q^6\le n$，必有 $n^2<8\lvert qj-an\rvert^3$ | [CubicRational](Erdos699/CubicRational.lean) |
| 严格版在 $i\ge44$ 的范围内至多有有限多个例外 | [Triangle](Erdos699/Triangle.lean)、[CountThird](Erdos699/CountThird.lean) 和 [Finite](Erdos699/Finite.lean) |
| $i\ge4,\ n\ge 2^{30}$ 时 $G>n$，至少有两个不同的公共素因子。$i\ge4,\ n\ge i^{128}$ 时 $n^9\le G^8$ | [Quartic](Erdos699/Quartic.lean) 和 [Growth](Erdos699/Growth.lean) |
| 对所有 $i\ge4$ 合并计数，在 $n\le 2^{1024\cdot2^t}$ 的范围内至多有 $2^{1024}+16t(35\cdot2049)^{11}$ 个例外行 | [Spacing](Erdos699/Spacing.lean) |
| $i=8,\ n\ge256$ 时 $n^{19}<2^{72}(8G)^8$。$8G$ 中每个素数对应的最高幂都整除 $n,n-1,\ldots,n-7$ 中的一项 | [Eighth](Erdos699/Eighth.lean) |

[Reduction](Erdos699/Reduction.lean) 证明了原命题与剩余情形的**双向等价**。它没有证明剩余情形。两个公共素因子可能都小于所需门槛。反例行数的上界也不能排除全部例外。

### 对所有下标同时计数

把有至少一对下标违反原命题的行记为例外行，一行只计一次。令 $E(N)$ 表示前 $N$ 行中例外行的数量。[Density](Erdos699/Density.lean) 中的 `exceptional_count` 证明了

$$
 N\ge 2^{5125}\quad\Longrightarrow\quad E(N)^5\le 20^5 N.
$$

因此 $E(N)/N\to0$，代码中的 `density_one` 直接验证了这个极限的量词形式。这个估计允许例外行存在。原问题要求对所有 $N$ 都有 $E(N)=0$。

三阶使用 [Foundation-0 的五次根计数思路](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/approximation/counting.md)。这里用一个整数 $F$ 给候选行分组。设 $n=Hu$，$H=2^h$，$u$ 为奇数，$M=(n-2)/2$，$Z=3j(n-j)/(n-1)$。在反例条件下 $Z$ 是整数，$3<Z\le2M$，且存在正整数 $F$ 满足

$$
 Z^2(Z-3)=8Fu^4 M^2.
$$

写 $L=8F$。由于 $Z^2$ 整除 $(Lu^2M)^2$，故 $b=Lu^2M/Z$ 为整数，满足 $b^2=L(Z-3)$。代入得到

$$
 2b^3+6Lb+2L^2u^2=HL^2u^3,\qquad Lu^2\le 2b,\qquad 2Fu^3<H.
$$

固定 $H,F$。若两行的奇数部分为 $u<v$，对应整数为 $b,c$，则两式交叉相乘后得到 $bv<cu$。代入 $bv+1\le cu$，比较立方差，可得 $u^2<4v$。

取 $4a\le h\le4a+3$，令 $A=2^a$。小于 $2A$ 的正奇数至多有 $A$ 个。若 $u\ge2A$，则 $F<A$，上面的间距保证每个 $F$ 至多对应一行。对 $a<k$ 求和，再加上 $2^{5k}$ 以内被 $2^{4k}$ 整除的行，得到至多 $9\cdot 2^k-8$ 行。

四阶及以上的计数见下文的行距估计。两部分相加得出，当 $k\ge1025$ 时，$E(2^{5k})+8\le10\cdot 2^k$。在相邻两个端点之间取上端点，即得开头对任意 $N$ 的结论。

### 四阶差商给出的更小指数

本节记 $g=\gcd(n,j)$ 与 $R=n/g$。对每个三阶反例，$R$ 为二次幂或二次幂的三倍。[整数约化](Erdos699/CubicCover.lean) 给出正整数 $X,C,q$，满足

$$
 4X^3=CR^2+3q^2,\qquad qg<3X,\qquad Cg^3<4R,
 \qquad 3q^2g^2+4CRg=12X^2+4C .
$$

固定 $R,C$ 后，[立方间隙引理](Erdos699/CubicGap.lean) 证明了行与列均唯一，适用于全部 $g\ge1$。先由立方差得 $X$ 落在长度小于 1 的区间内，再由第一个等式确定 $q$，最后一个等式的左侧随 $g$ 严格递增。

固定 $R\le4A^{29}$。若 $g<16A^7$，直接按 $g$ 计数。否则 $64C<A^8$，并且整数 $X$ 与 $f(C)=(CR^2/4)^{1/3}$ 相差不超过 $7/A^{14}$。按 $\lfloor\sqrt{64A^6 C}\rfloor$ 分组，组号小于 $A^7$。假设同组存在五个不同的 $C$。对 $f$ 与插值多项式之差连续使用四次罗尔定理，可得四阶差商的绝对值介于两个严格界之间。下界保证把函数值换成相应整数 $X$ 后差商仍非零。上界保证把这个差商乘以五个节点间的十个差值之后，绝对值小于 1。但这个乘积已经消去全部分母，应为非零整数，矛盾。因此每组至多贡献四行。

把 $R$ 中二次幂的指数每 29 层分成一段，得到 $E_3(2^{36k})+1170\le1171\cdot2^{7k}$。与四阶及以上的行距估计合并，得到

$$
 k\ge147\ \Longrightarrow\ E(2^{36k})+1170\le1172\cdot2^{7k}.
$$

任取 $N\ge2^{5256}$，取 $k=\lfloor\log_2 N/36\rfloor+1$，得到 $E(N)^{36}\le150016^{36}N^7$。[zpx320 的手稿第三节](https://github.com/zpx320/erdos-699/blob/fcc5e1a9ce9307a59f6701a2963b192e9bd5255b/paper/main.tex#L50-L86) 讨论了八点行列式与 $15/79+\varepsilon$ 的计数指数。这里的 Lean 证明只用五点，并给出显式常数。

### 两层差商给出的 $11/57$ 指数

固定 $R\le4A^{46}$。小于 $64A^{11}$ 的 $g$ 直接计数。其他行满足 $4096C<A^{13}$，并且 $X$ 与 $(CR^2/4)^{1/3}$ 的差至多为 $7/A^{22}$。将 $C$ 按 $\lfloor\sqrt{64A^9 C}\rfloor$ 分组，组数至多 $A^{11}$。

假设一组中有 21 个不同的 $C$。升序排列后选取第 1、5、9、13、17、21 个，记首尾为 $c,d$，最小间距为 $S$。在达到最小间距的两个点之间，连同端点共有至少五个原始点。[四阶差商](Erdos699/CubicDifference.lean) 给出 $c^{11}\le2^{15} S^{30}R^2$。由此结合分组宽度可证

$$
 2^{60}d^{14}<A^{66}S^{15}R^2,\qquad
 2^{18}(d-c)^{45}R^2<c^{14}.
$$

[五阶差商](Erdos699/CubicFifthDifference.lean) 中每个分母的绝对值至少为 $S^5$，所以第一条不等式保证误差小于主项。第二条保证乘上十五个间距之积后绝对值小于 1，与非零整数矛盾。详见 [六点插值](Erdos699/CubicSixNodes.lean) 和 [两层间距估计](Erdos699/CubicSixBounds.lean)。

因此每组至多 20 行。对固定的 $R$ 至多有 $84A^{11}$ 行。[对所有层求和](Erdos699/CubicSixCount.lean)，再与四阶及以上的行数界合并，得到 [exceptional_count_six](Erdos699/Density.lean)

$$
 N\ge 2^{5301}\quad\Longrightarrow\quad E(N)^{57}\le15855616^{57}N^{11}.
$$

新指数小于 $7/36$，但常数更大，故保留此前的两个估计。任一估计都允许存在反例。

### 六个点的三个差商给出的 $5/26$ 指数

固定 $R\le4A^{21}$。直接计数 $g<1024A^5$ 的行。其余行满足 $2^{20}C<A^6$，按 $\lfloor\sqrt{2^{20}A^4 C}\rfloor$ 分组。每组仍然从 21 个点中每隔四个选一个，记选出的六个横坐标为 $c_0<\cdots<c_5$，并记 $c=c_0,d=c_5$。令

$$
 M_k=\sum_{i=0}^5\frac{X_i c_i^k}{\prod_{j\ne i}(c_i-c_j)},\qquad
 D=M_0M_2-M_1^2,\qquad V=\prod_{i<j}(c_j-c_i).
$$

展开 $D$ 时，对角项消失，异点项的分子含有两个分母共有的差因子。因此 [$VD$ 是整数](Erdos699/CubicSixMinor.lean)。定义 $f(t)=(tR^2/4)^{1/3}$，$Y=f(c)$。把 $X_i$ 换成 $f(c_i)$ 得到理想差商 $I_k$。[差商中值定理](Erdos699/CubicMoments.lean) 给出各自的 $t_k\in[c,d]$，满足

$$
 729t_k^{5-k} I_k=a_k f(t_k),\qquad (a_0,a_1,a_2)=(22,-8,7).
$$

[分组宽度和四阶差商](Erdos699/CubicMinorBounds.lean) 保证 $100d\le101c$、$2^{64}c^{14}<A^{30}S^{15}R^2$、$(d-c)^{45}R^4<c^{22}$，其中 $S$ 为最小间距。由此[控制三个误差](Erdos699/CubicMinorDifference.lean)，得到

$$
 18Y\le729c^5M_0\le25Y,\quad |729c^4M_1|\le10Y,\quad
 6Y\le729c^3M_2\le9Y.
$$

由于 $18\cdot6>10^2$，可得 $0<c^8D<Y^2$。再用 $V\le(d-c)^{15}$ 和 $4Y^3=cR^2$ 即得 $0<VD<1$，矛盾。故每组至多 20 行。由[各层求和](Erdos699/CubicMinorCount.lean)和[全部下标的合并估计](Erdos699/Density.lean)得到

$$
 N\ge2^{5304}\quad\Longrightarrow\quad E(N)^{26}\le1472064^{26}N^5.
$$

该结论只给出例外行的数量上界。[另一份公开手稿](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-699-surfaces-20261214/README.md) 讨论了更小的候选行指数，以上 Lean 证明不依赖该手稿。

### 任意有理斜率与三分之一附近的完整区间

取 $0\le a\le q$，$q\ge2$，$\gcd(a,q)=1$。若 $|qj-an|\le D$，则 [rational_strip](Erdos699/Rational.lean) 在

$$
 n\ge34+34!\,(D+34q)^{22}
$$

时证明原命题，覆盖所有 $i$。这个界允许 $a,q,D$ 随行号变化，只要给定行满足不等式。

具体地，设 $s$ 是小于 $i$ 的素数个数，$k=\max(2s,s+2)$。对 $i\ge3$ 有 $k\le i$。取任一素因子 $r\mid q$。可在 $0\le t<k$ 中选出一项，满足 $r\nmid n-t$，且所有底数小于 $i$ 的素数幂因子都不超过 $i$。理由是每个小素数只能用大于 $i$ 的幂排除一个位置。若 $r<i$，每两个相邻位置中至少一个不被 $r$ 整除，其余只有 $s-1$ 个小素数可排除位置。若 $r\ge i$，则 $r$ 本身至多排除一个位置。

在反例条件下，$n-t$ 中底数不小于 $i$ 且大于 $i$ 的素数幂 $Q$ 满足 $j\bmod Q=b\le t$。于是 $Q$ 整除 $q(j-b)-a(n-t)$。因为 $q\nmid n-t$，每个这样的差都非零。遍历 $0\le b\le t$，把较小的幂计入 $i!$，可得

$$
 n-i<i!\,(|qj-an|+qi)^k.
$$

已排除 $i\ge35$，所以 $s\le11$，得到统一的 22 次幂界。

对于 $n-2\le3j\le n+i+1$，[near_third](Erdos699/Third.lean) 直接排除了**所有行**。此时同时保留 $0\le t<i$ 中所有满足 $3\nmid n-t$ 的位置。上面的非零差在 $q=3,a=1$ 时绝对值至多 $2i$，所以底数至少为 $i$ 的素数幂都只能是 $[i,2i]$ 中的单个素数。底数小于 $i$ 的每种素数只保留一个最高幂，其余贡献由位置间距离的乘积控制。

Lean 内核核对 $3\le i\le34$ 和 $n\bmod3$ 共 96 组常数，包括每个距离乘积的整除关系。其余比较通过 $n\ge35i$ 时的幂次单调性完成。若 $j\le12i$ 则直接使用已有定理。因此这些常数的有限检查不限制 $n$。

### 靠近中央的两列

令 $w=n-2j$，考虑 $n-i+1,\ldots,n$ 中最大的 $\lfloor i/2\rfloor$ 个奇数。如果某个奇数 $n-t$ 有一个素数幂因子 $q=p^e>i$，其中 $p\ge i$，第一列在模 $q$ 时必进位。反例要求 $s=j\bmod q\le t$。所以 $q$ 整除 $2s+w-t$。这个数为奇数且大于 $-q$，因而是正数，并且落在 $[w-i+1,w+i-1]$ 中。

对每个素数，只保留在这组奇数中最大的对应素数幂。其余各项中的同一素数幂都整除它们到最大项的下标距离，合在一起可用 $(\lfloor i/2\rfloor-1)!$ 控制。由此得到 [Middle.gap](Erdos699/Middle.lean) 的一般乘积不等式。对于 $w\le3$，只须核验 $3\le i\le34$ 的常数，再使用 $n>24i$ 时的幂次比较。其他情形已有独立证明。

### 第 12、15 列

第 12、15 列由 [SlotColumns](Erdos699/SlotColumns.lean) 给出完整证明。对 $8192\le n<16384$ 用额外 1012 个短区间。对 $16384\le n<2^{147456}$ 使用 59 个分段和 894 个模逆元。无穷段保留各个小素数的最高幂在相邻整数中的位置。若两个最高幂落在同一项，它们的积至多是 $n$。若位置互异，抽屉原理保证有一个出现在指定的上升乘积里，可以在阶乘比较中保留这个因子。把这两个分支与[不对称帕德多项式的公共因子](Erdos699/SlotDivisor.lean) 合并，得到原结论。

### 第 11、13 列和第 16 到 25 列

[AsymColumns](Erdos699/AsymColumns.lean) 将证明分成三段。$n<8192$ 时由 1149 个素数区间覆盖第 11 到 25 列。对 $8192\le n<2^{32768}$，使用 45 个分段和 783 个模逆元，递归验证每一次分支的两个子区间。无穷段将[整数帕德恒等式](Erdos699/AsymForm.lean) 的三个次数分开选取，并用截断的负二项式级数控制第二个多项式。对多个素数对的界做分支合并，得到下节素数幂乘积 $L$ 满足 $(2^c L)^3\le n^{3s-d}$。从第 11、13、16、18、20 列开始的五段分别取 $(c,d)=(3,2),(3,3),(6,3),(6,4),(9,5)$。最后与阶乘系数精确比较，得到上述各列的原结论。

### 第 23、26、32 列

对下节的素数幂乘积 $L$，这三列需要更强的估计 $(1600 L)^3\le n^{3s-2}$。在 $8192\le n<2^{32768}$ 时使用 23 个区间的整数证书。在更大的行上，[公共因子引理](Erdos699/PadeDivisor.lean) 证明，次数为 $4r$ 或 $4r+1$ 的帕德多项式的每个系数乘以 $(4r+1)\binom{3r}{r}$ 后都能被 $\binom{6r}{2r}$ 整除。将其用于相邻两项的[分离估计](Erdos699/SharpBound.lean)，再合并七个有重叠的素数对给出的限制。各列的统一入口是 [covered_columns](Erdos699/Reduction.lean)。

### 第 27、30、33 列

设 $s$ 是小于 $i$ 的素数个数。对每个这样的 $p$，取能整除 $n-33,\ldots,n$ 某一项的最大 $p$ 幂，将它们的乘积记为 $L$。在 $n\ge8192$ 时，[加权阶乘比较](Erdos699/PadeColumns.lean) 只需 $(4096L)^3\le n^{3s-1}$。

对 $8192\le n<2^{8192}$，模逆元给出相邻两个倍数的商的余数。检查从 $-33$ 到 $33$ 的全部差值即可控制整段区间。对 $n\ge2^{8192}$，取相邻数对 $(17,16),(243,242),(50,49)$，分别控制素数对 $(17,2),(3,11),(5,7)$。用[整数帕德恒等式](Erdos699/Pade.lean) 和[分离界](Erdos699/PadeBound.lean) 证明每对至少有一个最大幂受到限制。三对没有重复底数，所以可以把三个界相乘。这一步没有行号上限。

### 第 28、31、34 列

对 $n\ge8192$，设 $p\in\{2,3,5,7,11,13\}$。若第一列在模 $p^a$ 下发生进位且 $p^a>n/7$，则 $n$ 前面至多 33 个位置内（包括 $n$ 自身）有一个数 $up^b$，其中 $1\le u\le 6$ 且 $p\nmid u$。两个不同底数若都发生这种情况，就会给出两个至少为 8159、相差不超过 33 的数。

[PowerSieve](Erdos699/PowerSieve.lean) 对 371 组底数与余因子排除了这种可能。开始时两个指数都遍历从最小可行值起的全体自然数。每个节点细分两条等差数列，验证选定模数下的周期恒等式。只有两个余数的环形距离不超过 33 时，才须继续检查子节点。2200 个节点覆盖所有指数，没有指数上限。

因此至少五个素数的进位只会出现在 $p^a\le n/7$ 的位置。在三列的加权阶乘估计中，将每个底数的上限单独截断。记 $s$ 为小于 $i$ 的素数个数，$L$ 为这些底数不超过各自上限的最大幂的乘积。于是 $7^5L\le n^s$，而三个临界指数的比较只需 $16000L<n^s$。较小的行由 451 个相接的区间覆盖。另有 [Python 核对程序](scripts/verify_power_sieve.py) 独立重算证书及阶乘常数。

### 整个第 29 列

在 $60\le n<18000$，每个小区间提供一个素数 $p>34$，使 $n<4p$ 且 $n\bmod p<29$。若 $j$ 列没有在模 $p$ 下进位，只可能有 $p\le j\le p+28$。需要时再提供一个素数 $q$，覆盖这个区间的所有列。Lean 内核检查 807 个区间及其衔接。

在 $n\ge18000$，沿用 Open Math Agents 的阶乘估计，取 $K=19,m=29$。在 28 个端点之间用素数幂乘积的单调性比较两侧。最后一段的指数差为 $271-9\cdot29=10>0$，所以一次比较可覆盖剩余的全部自然数。

### 三阶立方间隙与二次幂排除

这里继续用 $g,R,X,C,q$ 表示三阶约化参数。由 $3q^2g^2+4CRg=12X^2+4C$ 得 $qg<2X$。对 $1\le w\le g^2$，[CubicGap](Erdos699/CubicGap.lean) 给出

$$
 4(wX-1)^3<w^3CR^2<4(wX)^3.
$$

因此 $CR^2/4$ 不能是有理数的立方。另一个限制来自[范数方程](Erdos699/CubicNorm.lean)。若 $X$ 为奇数，$X^3=eA^2+3B^2$，$e\in\{1,2\}$，$A>0$ 且 $\gcd(X,A)=1$，则 $2^k\mid A$ 蕴含 $4^k\le X$。证明对 $Bu-Av$ 模 $X$ 的余数用抽屉原理，构造满足 $eu^2+3v^2=X$ 的整数对。将 $Bu-Av\equiv0\pmod X$ 立方并用范数恒等式，得到 $A^2=u^2(eu^2-9v^2)^2$。括号内是奇数，故 $2^k\mid u$。

若 $C=eT^2$ 且 $\gcd(X,T)=1$，约化方程先排除 $3\mid R$，从而 $R$ 为二次幂。取 $A=TR/2$ 和 $B=q/2$，上述引理给出 $(R/2)^2\le X$，与 $X<R$ 和 $R>12$ 矛盾。特别地，$C$ 不能是任何二次幂。由 $C+3\equiv3g^2\pmod8$ 得 $C\ge5$，且 $g$ 为奇数时 $C\ge24$。再由 $4g^2X\le3n$ 得 $16Cg^4<27n$，给出第一组必要条件。详见 [CubicExclusion](Erdos699/CubicExclusion.lean)。

对任意奇因子 $u\mid n$，当 $u\nmid g$ 时，三阶的素因子条件给出 $u\mid3g$、$3\mid R$ 和 $3\nmid j$。此时可写 $X=3x$，其中 $x\equiv1\pmod3$，又有 $81\mid C$。若 $C=81\cdot2^a$，约化方程变为 $x^3=eA^2+B^2$，其中 $e=3$ 或 $6$，且 $R/6$ 为整除 $A$ 的二次幂。此时用 [dyadic_swapped](Erdos699/CubicNorm.lean) 得出 $(R/6)^2\le x<R/3$，与 $R>12$ 矛盾。所以 $C\ge243$，若 $g$ 为奇数则 $C\ge1944$。两种整除情形合并后均有 $24u^4\le Cg^4$，由此得到 [CubicOddSharp](Erdos699/CubicOddSharp.lean) 中的 $128u^4<9n$。

进一步，[最短向量与三次式](research/CubicLattice.md) 给出只涉及较小参数的必要条件。对 $C=ew^2$ 且 $\gcd(X,w)=1$ 的每一种分解，都必须存在正整数 $k,p,d$ 使 $k^2\le4e$ 且 $k^3=p^2+3ed^2$。不可约性在这里保证 $p,d$ 均不为零。结合模 8 的限制得到 $C\ge24$，若 $g$ 偶则 $C\ge29$。代入 $16Cg^4<27n$ 就是结果表中的统一公因子界。

再用 [三整除性](Erdos699/CubicThreeQ.lean) 得 $3\mid q$。这使小范数方程中 $3ed^2$ 在两类情形下变为 $27ed^2$。由此得到 $C\ge77$，若 $g$ 为奇数则 $C\ge216$。对任意奇因子 $u\mid n$，包括 $u\nmid g$ 时，均有 $216u^4\le Cg^4$。代入 $16Cg^4<27n$ 得 $128u^4<n$。再对 $27\mid C$ 的情形除以 27，新的格排除 $C=27\cdot 2^a$ 的整个族。重新使用小参数检验得到 $392u^4\le Cg^4$，故 $6272u^4<27n$。详见[小范数推导](research/CubicLattice.md)的第五、六节。

### 三阶不可约性与任意分母的距离界

沿用四阶差商一节的 $g,R,X,q$，并记 $J=j/g$。[CubicForm](Erdos699/CubicForm.lean) 证明，对任意整数 $a,w$，只要 $w\ne0$，就有

$$
 0\ne P(wJ-aR,w)\equiv0\pmod{R^2},\qquad P(y,w)=3y^3-3Xyw^2+qw^3.
$$

整除性来自 $3J^2-X=R(3J-gX)$ 和 $P(J,1)$ 的整除性。非零性使用 $Y^3-9XY+9q$ 在有理数域上的不可约性。若有有理根，它必为三的整数倍 $3y$。配方得到 $R\mid6(J-y)(2J+y)$，两个因子中恰有一个为奇数。利用 $R$ 的素因子限制和 $(gy)^2\le2n$，与分母 6 或 12 的有理逼近界矛盾。问题背景参见 [Plasma 的三次不可约性笔记](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_irreducibility)。

对任意正整数 $w$ 和非负整数 $a$，记 $r=\lvert wj-an\rvert$。由上式得到 $gn^2<3r\max(r^2,nw^2)+3nw^3$。特别地，$r\le w$ 蕴含 $gn<6w^3$。这个结论不要求 $w$ 小于预先选定的上界。

[CubicThreeCurve](Erdos699/CubicThreeCurve.lean) 还排除了 [Plasma 标签分类](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_label_families) 中的一整条三次曲线。若

$$
 -27j^3+27j^2n+27j^2-9jn^2-18j+n^3+5n^2-22n+16=0,
$$

则三阶原结论成立。证明用整除关系确定行的奇数部分与模 27 的剩余类，再用模 73 的矛盾排除所有行号。

### 三阶相邻两数的限制

对反例的任一方向 $J\in\{j,n-j\}$，记 $C=n-J$。对每个奇因子 $u\mid n$，可得 $u(n-1)(n-2)\mid J(J-1)(J-2)$。若 $P$ 同时整除 $J$ 和 $n-1$，则

$$
 u(n-2)P^3\mid J(C-1)(n+C-2).
$$

把右边写成 $y(T^2-y^2)$，其中 $T=n-1,y=C-1$。利用 $4T^6-27y^2(T^2-y^2)^2=(T^2-3y^2)^2(4T^2-3y^2)$ 得 $27u^2P^6<4n^4$。当 $j$ 是偶数时可加强为 $108u^2P^6<n^4$。若 $2^d$ 同时整除 $n,j$，还可在前一个界中将 $u$ 换成 $2^d u$。

设 $Q\mid (n-2)/2$。若 $Q\mid j-1$，则 $4Q^2<3n$。若 $Q\mid J$，则 $d=3J(n+J-2)/(Q^2(n-1))$ 为正整数，$u\mid d$ 且 $dQ^2<6n$。偶数列满足 $8\mid d$，奇数列满足 $d\equiv 3\pmod4$。所以 $Q^2<2n$，而 $Q^2\ge n$ 只能出现在 $d=3$、$u\in\{1,3\}$、$j$ 为奇数、$J=n-j$ 的情形。这些限制也适用于余数相同的一组素数幂的乘积。

### 三阶的无穷范围与有限检查

把 $n$ 写成 $2^h u$，其中 $u$ 为奇数。早期筛法使用较宽的奇数部分估计 $127u^3<27\cdot 2^h$。若 $h<18$，则 $u<64$。再利用 $n-1\mid3j(j-1)$，可知 $\gcd(n-1,3j)$ 与 $\gcd(n-1,j-1)$ 中至少一个不小于 $\sqrt{n-1}$。枚举这个因子的余因子就能覆盖全部候选列。Lean 内核检查每个候选的必要整除条件，得出反例只能在 $h\ge18$ 时出现。

再取 $18\le h<40$。对每个允许的奇数 $u$，[CubicSieve](Erdos699/CubicSieve.lean) 首先尝试用上面的 $P$ 或 $Q$ 排除整行。其余行从 $u\mid3j$ 出发，逐个加入 $n-1$ 的素数幂 $q$。由于 $n-1\mid3j(j-1)$ 且 $j$ 与 $j-1$ 互素，$3j$ 模 $q$ 只能是 0 或 3。每步都验证逆元并覆盖两种余数。最终模数 $m$ 满足 $4m>3n$，故对余数 $x$ 只需检查 $3j=x$ 或 $3j=x+m$。两种候选都须满足 $u(n-1)(n-2)\mid j(j-1)(j-2)$。

这一段有 11776 条行证书。再用 909 条证书覆盖 $40\le h<50, n\le10^{15}$ 的候选行。所有素性都通过阶乘最大公因数或递归 Lucas 证书证明。区间起止、每个奇数的覆盖、所有分支及终点不等式均由 Lean 检查。可在安装 GNU Coreutils 的环境用 `python3 -I -B scripts/generate_cubic_rows.py` 重建并比对输入。运行 Lean 无需调用生成程序。

因此 [i3_certified](Erdos699/CubicLarge.lean) 给出两个结论。$2^{40}\nmid n$ 时，无论 $n$ 多大，三阶成立。$n\le10^{15}$ 时，无论二进赋值多高，三阶也成立。

[进一步的证书](Erdos699/CubicFrontier.lean) 利用两种互补的检查。写 $n=Hu$，其中 $H=2^h$，$u$ 为奇数。对任意反例，[整数缩放](Erdos699/CubicScaled.lean) 给出正整数 $F,W,y$，满足

$$
 W^3=54FH^2+y^2,\quad yu<3W,\quad 128Fu^3<27H.
$$

对 $40\le h<54$ 的每一层，选取整数 $b\ge3$，较小的 $u<b$ 仍用行证书。当 $u\ge b$ 时，$y<W$，故 $(W-1)^3\le 54FH^2<W^3$，确定了唯一的 $W$。每个可能的 $F$ 都有一个经 Lean 检查的整数 $w$ 满足该区间条件和 $9w^2\le b^2(w^3-54FH^2)$，与 $yu<3W$ 矛盾。对 $54\le h\le66$ 则只检查 $n\le10^{20}$ 的行。更高赋值自动有 $n>10^{20}$。

新增的 23,355 条行证书和 39,311 条立方间隙证书均由 Lean 内核检查。用 `python3 -I -B scripts/generate_cubic_extension.py` 可另行重建并比对。由此得到 $2^{54}\mid n$ 和 $n>10^{20}$ 两项必要条件。二进赋值仍未得到上界。

令 $M=(n-2)/2$。若 $M$ 的某个外侧余数类别缺失，则取 $x=j$ 或 $x=n-j$，可得 $3x(x-1)=2aM(2M+1)$，其中 $a\in\{1,2\}$。将 $M=AB$ 按整除 $x$ 或 $x-1$ 拆分。正整数 $D=(3x+2aM)/A^2$ 和 $E=(3(x-1)-2aM)/B^2$ 满足 $DE=8$。另一方面，二次互反律的补充律给出 $A^2\equiv B^2\equiv1\pmod{16}$。于是 $D-E\equiv3-4a\pmod{16}$，与 8 的所有因数分解矛盾。中间余数类别由模 8 的计算单独处理。

当 $n=\delta X^2$ 且 $\delta\in\{1,2\}$ 时，[CubicRational](Erdos699/CubicRational.lean) 还证明三阶反例要求每个整除 $X-1$ 的素数幂 $Q$ 都满足 $Q^8<2^{16}n^3$。结合 $2^{18}\mid n$ 及更精确的余因子估计，可排除全部 $n=(p^k+1)^2$、$n=2(p^k+1)^2$，其中 $p$ 为素数。

若 $n=X^2$，写 $X-1=DQ$ 或 $X+1=DQ$。只要 $Q\mid j$ 或 $Q\mid n-j$，就有 $X<2^{19}D^{12}$。这里 $Q$ 可以是多个素数幂的乘积，$D$ 与 $Q$ 也可以有公因子。详见 [SquareCofactor](Erdos699/SquareCofactor.lean) 和[消元过程](research/SquareCofactor.md)。

### 加权乘积与行距

对质数 $p$，令 $e$ 是 $\binom ni/G$ 中 $p$ 的指数。若 $e>0$，比较两个二项式系数的进位个数，可以找到 $s+t<i$，使 $p^e$ 同时整除 $j-s,n-j-t,n-s-t$。为每个方向按位置赋予递减权重，相乘后就控制了整个商。四阶增加 van Doorn 和 Rocca 的二次因子，得到 $\binom n4^6\le n^{17}G^6$。

对 $4\le i<35$ 的反例，按每个小素数记录 $G$ 中相应素数幂的二进对数所处的小区间以及 $n$ 对该幂的余数。两行记录相同，则每个素数对应的较小幂都整除行号之差。把这些下界相乘，再利用 $G^8\ge n^9$，即可排除同一区间内的重复记录。35 以下共有 11 个素数。每次把行号的二进制位数上限翻倍，只需增加 16 个区间，每个区间至多有 $(35\cdot2049)^{11}$ 种记录。

### 与第二个下标无关的估计

令 $W=\binom ni$，$A=\binom nk$，$X=\binom jk\binom{n-j}{i-k}$。Vandermonde 恒等式给出 $X\le W$。假设没有公共素因子 $p>i$。对每个 $p>i$，分两种情况比较 $WA$ 与 $X$ 的 $p$ 进赋值。

* 若 $p\nmid A$，由 $W\mid\binom nj X$ 可得 $v_p(W)\le v_p(X)$。
* 若 $p\mid A$，长度为 $i$ 的连续整数中至多有一个 $p$ 的倍数。于是 $p\nmid\binom{n-k}{i-k}$，且 $v_p(W)=v_p(A)$。通过二项式系数乘法恒等式，$X$ 的两个因子各自至少含有 $p^{v_p(A)}$。

所以 $WA$ 中由 $p>i$ 组成的部分整除 $X$。其余每个素数对 $W,A$ 分别贡献至多 $n$，消去 $W$ 即得估计。取 $k=\lfloor i/2\rfloor$，结合切比雪夫素数计数上界可得随 $i$ 增大的反例必须有 $n/i$ 有界。弱素数定理保证此时充分大的 $n$ 在 $(n-i,n]$ 内有素数，产生矛盾。

[Martini v0.6.1 的三个新增行族](Erdos699/MartiniRows.lean)均可由本库已有的三阶或四阶定理推出。[对照记录](research/RepositoryReview.md#martini-v061-的三个行族)列出每条命题的条件和对应引理。

## 尚未完整形式化的研究笔记

* [第四列起的统一有限范围](research/FiniteRows.md) 汇总已有 Lean 定理、纸笔推导和独立整数程序。计算只涉及 $i\ge4$ 且 $n<2^{16\,000\,000}$ 的范围，未转成完整的 Lean 证明。
* [第六列](research/SixSpectral.md)、[位置限制](research/SixPositions.md) 与[第七列](research/SevenSpectral.md) 分开列出有限计算和依赖外部预印本的部分。[五组素数幂比较](Erdos699/SixPositionCaps.lean) 已由 Lean 核验。
* [第七列的多项式方法限制](research/SevenBarrier.md) 给出两组整数证书，说明仅靠所列十个两两估计与格点重数仍有缺口。[连续三个位置的障碍](research/SevenAPBarrier.md) 检查了加入平方差估计前的六个排列。两份笔记的曲线交数论证尚未形式化。
* [三阶的另一种计数尝试](research/CubicCountNineFiftieths.md) 是待复核的纸笔草稿。上面的 $5/26$ 定理没有引用该草稿。

* [第四列的多项式重数](research/QuarticObstruction.md) 给出三个位置的指数限制，配有独立的整数与有理数运算检查。
* [第 9、14 列的谱高度估计](research/NineSpectral.md) 讨论在外部预印本定理的前提下如何覆盖无穷段。独立程序只复算有理常数。[第九列](research/NineMethod.md)和[第十四列](research/FourteenMethod.md)的 Lean 证明均不依赖该预印本。

* [三阶的六次覆盖](research/CubicCover.md) 给出一种可能的公因子估计。中间的谱高度不等式尚未核实，全体行的计数不依赖它。
* [三阶与有理逼近](research/CubicFarey.md) 区分了已有 Lean 证明的距离界与手算的加强。
* [三阶与固定曲线](research/CubicCurve.md) 讨论插值和代数斜率，涉及外部丢番图逼近定理。
* [八阶的谱高度论证](research/IndexEight.md) 尝试将 OpenAI 的谱高度预印本与[整数验证器](research/check_index_eight.py) 衔接。有限计算已经复跑，尚未在 Lean 中证明谱高度输入和整个区间覆盖。这部分不用于推导仓库内的 Lean 定理。另有[独立的第八列 Lean 结果](research/EightMethod.md)，包括更大的有限覆盖和无穷段必要条件。

## 复核

使用 Lean 4.37.1 和 Mathlib 4.37.1。依赖版本由 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 共同锁定。安装 elan 后运行以下命令。

```sh
lake exe cache get
scripts/verify.sh
scripts/replay.sh
python3 -I -B scripts/verify_oma_band.py
python3 -I -B scripts/verify_power_sieve.py
python3 -I -B scripts/verify_pade.py
python3 -I -B scripts/verify_sharp.py
python3 -I -B scripts/verify_asym.py
python3 -I -B scripts/verify_slot.py
python3 -I -B scripts/verify_ten.py Erdos699
python3 -I -B scripts/verify_seven.py Erdos699
python3 -I -B scripts/verify_seven_weights.py Erdos699
python3 -I -B scripts/verify_seven_squares.py Erdos699
python3 -I -B scripts/verify_seven_012.py Erdos699
python3 -I -B scripts/verify_seven_caps012.py Erdos699
python3 -I -B scripts/verify_seven_levels210.py Erdos699
python3 -I -B scripts/verify_seven_four_sharp.py Erdos699
python3 -I -B scripts/verify_seven_210.py Erdos699
python3 -I -B scripts/verify_seven_102.py Erdos699
python3 -I -B scripts/verify_seven_dynamic_five.py Erdos699
python3 -I -B scripts/verify_seven_tight_pair.py Erdos699
python3 -I -B scripts/verify_seven_tight_refined.py Erdos699
python3 -I -B scripts/verify_seven_floor120.py Erdos699
python3 -I -B scripts/verify_seven_120A.py Erdos699
python3 -I -B scripts/verify_seven_102pair.py Erdos699
python3 -I -B scripts/verify_seven_021F.py Erdos699
python3 -I -B scripts/verify_seven_middle_five.py Erdos699
python3 -I -B scripts/verify_seven_limits.py Erdos699
python3 -I -B scripts/verify_seven_barrier.py
python3 -I -B scripts/verify_edge.py Erdos699
python3 -I -B scripts/verify_nine.py Erdos699
python3 -I -B scripts/verify_row.py Erdos699
python3 -I -B scripts/verify_six.py Erdos699
python3 -I -B scripts/verify_eight.py Erdos699
python3 -I -B scripts/verify_eight_initial.py Erdos699
python3 -I -B scripts/verify_labels.py Erdos699
python3 -I -B scripts/verify_cubic_edge.py Erdos699
python3 -I -B research/verify_quartic.py
python3 -I -B research/verify_nine_spectral.py
python3 -I -B research/check_index_eight.py
scripts/verify.sh --require-solution
```

最后一条会在原定理缺失时返回非零。可选的 `scripts/replay.sh` 保留逐模块、独立进程复检方式。根模块只包含导入。Lean 4.37.1 已包含 [Lean 4.36 的模块路径缓存修复](https://github.com/leanprover/lean4/pull/16320)，构建完成后也可用 `lake env leanchecker --verbose Erdos699` 在同一进程中复检。

审计逐个检查项目中的定理及其传递公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。若出现 `Erdos699.erdos_699`，还会核对它的类型是否精确匹配原命题。CI 在推送、拉取请求和手动触发时运行。每次审计还会独立核对第七列、第九列、第十四列、所有 $i\ge9$ 以及所有 $i\ge10$ 的定理类型，并分别报告这些结果与原命题的状态。

### 可选的 GPU 复算

Linux 上有 NVIDIA 驱动和支持 `sm_80` 的 GPU 时，可以用下列命令直接复算第七列、第九列和第十四列的分段取整不等式。脚本从 Lean 源文件提取权重和区间，先检查整数位宽，再在 GPU 上计算各个跳点、区间端点和最大差值。可在命令后指定一个或多个表文件。

```bash
python3 -I -B scripts/verify_seven_gpu.py
python3 -I -B scripts/verify_seven_gpu.py Erdos699/NineFinalGcd*.lean
python3 -I -B scripts/verify_seven_gpu.py Erdos699/FourteenGcd*.lean
```

有 NVIDIA 设备时，下面的插值复核也会自动使用 GPU。它需要 CUDA 12 的 NVRTC 库。可使用系统库、通过 `NVRTC_LIB` 指定库的完整路径，或仅在项目内安装依赖。

```bash
python3 -m pip install --target .lake/nvrtc nvidia-cuda-nvrtc-cu12
python3 -I -B scripts/verify_seven_102pair.py --gpu Erdos699
python3 -I -B scripts/verify_seven_021F.py --gpu Erdos699
python3 -I -B scripts/verify_fourteen_gpu.py Erdos699
```

GPU 每批使用 256 个模数，所有批次的模数两两互素。检查每个泰勒系数前，先验证模数乘积大于系数绝对值的上界。组合系数的正负由多字整数运算单独检查。没有 NVIDIA 设备的 CI 运行器用 Python 整数直接展开第七列的插值式。第十四列在 CI 中由 Lean 完整检查，另附的 `verify_fourteen_gpu.py` 仅供 GPU 复核。指定 `--gpu` 时，驱动或库不可用会报错。

这些步骤用于搜索和独立复核。Lean 证明和 GitHub Actions 的公理审计均不依赖 CUDA，也不读取 GPU 的计算结果。

## 来源和范围

[十四个仓库的交叉核查](research/RepositoryReview.md)列出所读版本、借鉴的思路和各项结果的适用范围。

* [Open Math Agents 的 R3](https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/reductions/Erdos699.erdos_699.R3.lean)、[全体大指标证明](https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/reductions/Erdos699.erdos_699.R3.H2.R2.lean) 与[四倍范围证明](https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/proofs/Erdos699.erdos_699.R3.H1.lean) 提供了素数区间、进位估计和相邻区间核验方法。这里移植了无条件证明，重做了十二倍范围和第 29 列的证书。各文件保留作者署名，见 [Apache 2.0](LICENSES/Apache-2.0.txt) 和 [上游 NOTICE](LICENSES/OpenMathAgents-NOTICE.txt)。
* [Plasma AI 三阶余数分类](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups) 给出了三个类别均非空的结论。这里对两个外侧类别使用上面的乘积恒等式。
* [van Doorn 和 Rocca 的加权乘积及四阶二次曲线](https://erdosproblems.ai/wiki/library/factorials_binomials/van_doorn_rocca_2026_partial_progress_erdos_problem_699/proposition_4_3) 是多项式构造的来源。这里直接对约去最大公约数后的整个商证明整除性。
* [Foundation-0 的相邻因子界](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/cubic/README.md) 是两组素数幂估计的来源。这里用整除转移、整系数多项式和模 4 的余数证明。
* [Foundation-0 三阶分析](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/frontier/README.md) 给出了奇数部分估计的思路。

* [Liam Price 的结果汇总](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0699/claims) 已记载 $n=2j$ 等情形。
* [Erdős Problems #699](https://www.erdosproblems.com/699) 收录了原问题和部分进展。
* [Paul Lee 的 Lean 证明](https://github.com/Paulee314/erdos699-lean/tree/b45542b556275d0dbcd9275ca9b4b341d0f47337/Erdos699) 提供了 LeeBasic 和 LeeI3。后者改用 Mathlib 4.36 的赋值接口。上游题目与这两个文件沿用 [Apache 2.0 许可](LICENSES/Apache-2.0.txt)。
* [Edwin Jongsma](https://github.com/dionyziuz/erdos699-palomar) 已形式化有界比值情形。此处用 Mathlib 4.36 的弱素数定理直接推导了严格版本。
* [Plasma AI 的研究记录](https://erdosproblems.ai/wiki/research/erdos_699)、[有效有限性手稿](https://github.com/zpx320/erdos-699) 和 [Foundation-0 的计算研究](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/README.md) 讨论了更具体的范围和界。这里没有把这些手稿或计算结果当作 Lean 证明的前提，也不主张结果的优先权。
