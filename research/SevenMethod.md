# Erdős 第 699 题的第七列

[Lean 定理 `Erdos699.Seven.column_seven`](../Erdos699/SevenClosure.lean) 证明，对所有 $7<j\le n/2$，都有素数 $p\ge7$ 同时整除 $\binom n7$ 和 $\binom nj$。证明沿用 [Plasma AI 公开的第七列证明](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete) 中的素数幂位置、插值和联合 Padé 估计思路。下文给出本仓库采用的整数证书和各步的 Lean 入口。

## 反证假设与位置分类

对 $7<j\le n/2$，若 $G=\gcd(\binom n7,\binom nj)$ 没有素因子 $p\ge7$，则必有 $n\ge 2^{900000000}>10^{270900000}$。在 $n,n-1,\ldots,n-6$ 中取最大的 $2,3,5$ 的幂，分别记为 $P_2,P_3,P_5$，令 $P_p\mid n-t_p$。这三个位置唯一，且
$$
(t_2,t_3,t_5)=(n\bmod8,n\bmod9,n\bmod25),\qquad
\{t_2,t_3,t_5\}=\{0,1,2\}.
$$
六个排列均可排除。先排除 $(0,1,2),(2,1,0),(2,0,1),(1,2,0),(1,0,2)$，得到[唯一剩余排列](../Erdos699/SevenReduction.lean) $(0,2,1)$。最后再用[两条插值下界和 48 条联合估计](../Erdos699/SevenOrder021.lean)排除它。[全题的等价归约](../Erdos699/Reduction.lean) 由此去掉了 $i=7$。

## 只剩最后一个排列时的行号限制

* 余数只能是 $n\bmod1800=776$。
* 对任意 $k\ge3$ 且 $5^{11k}\le n^5$，三个余数 $n\bmod 2^k,n\bmod 3^k,n\bmod 5^k$ 仍为原来的三个位置。特别地，$k=100000$ 对所有候选行都成立。因此模 $30^{100000}$ 的余数至多有一个。它同时满足 $2^{100000}\mid n$、$3^{100000}\mid n-2$、$5^{100000}\mid n-1$。见 [SevenResidues](../Erdos699/SevenResidues.lean)。
* $n,n-1,n-2$ 各自有一个大于 $\sqrt n$ 的素数幂因子，三个底数恰为 $2,3,5$。三个模数的指数可以独立选择，只需各自至少为 3，且相应模数不超过 $\sqrt n$。见 [lift_sqrt](../Erdos699/SevenResidues.lean)。
* 任意两行反例 $n<m$ 同为偶数，故 $n^{21}<(m-n)^{10}$。在 $[N,N^{21/10}]$ 内[至多有一行](../Erdos699/SevenReduction.lean)。同一行的多个 $j$ 只计一次。

## 有限段

[SevenInitial](../Erdos699/SevenInitial.lean) 覆盖全部 $n<2^{524288}$。最小合法行号是 16。在 $[16,65536)$ 中有 2326 个短区间，其中 267 个直接约束素数幂。其余部分分成 107 个区间，使用 765 个模逆元和 1903 个树节点。每个模逆元在 Lean 中从小初值逐步提升，最终还要直接检查乘积的余数。

具体地，若 $A\mid n-u$、$B\mid n-v$ 且 $Az\equiv1\pmod B$，便有 $(n-u)/A\equiv(v-u)z\pmod B$。检查 $-6\le v-u\le6$ 得到在每个区间不可能同时达到的两个幂次。合并分支给出 $2P_2P_3P_5\le n^2$，再用 $K=4,m=6$ 的[阶乘比较](../Erdos699/SevenCompare.lean) 得到矛盾。该比较采用 Open Math Agents 的引理，原始声明与许可见源文件。

### 从初始段接到公开证明的有限段终点

[Plasma AI 的第七列证明](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete)在 $n\le10^{100000001}$ 与 $n-6\ge10^{100000000}$ 之间有重叠。这里以另一种区间划分在 Lean 中覆盖前一段。该步骤用到后文已经独立证明的四种排列和层数下界，它们只需要初始段给出的 $n\ge2^{524288}$，故没有循环依赖。

令 $2^a\le n$，取 $e=\lfloor51a/80\rfloor$、$f=\lfloor3a/14\rfloor$。由 $a_2\ge1534$、$a_5\ge1206$ 以及 $5^3\le2^7$，可知 $2^e\mid n-t_2$，$5^f\mid n-t_5$。四种排列均有 $|t_2-t_5|=1$。写 $n-t_5=5^fu$，则 $5^fu\equiv\pm1\pmod{2^e}$。

对目标指数 $b$，令 $g=b-\lfloor30f/13\rfloor$。Lean 内核检查 $5^fz\equiv1\pmod{2^e}$ 以及 $2^g\le z\le 2^e-2^g$。因此无论符号如何，均有 $u\ge2^g$。结合 $2^{30}\le5^{13}$ 得 $n\ge5^f2^g\ge2^b$。[53 个区间](../Erdos699/SevenLargeBands.lean)首尾相接，[拼接定理](../Erdos699/SevenLargeCRT.lean)将下界逐次提高到 $2^{332200004}$。再用 $10^{500}\le2^{1661}$ 与 $10<2^4$，得到严格不等式 $10^{100000001}<2^{332200004}$。定理 `through_decimal` 保留了原来的素数门槛与全部合法的 $j$。

## 无穷段

### 三个素数各自的下界

[SevenConics](../Erdos699/SevenConics.lean) 把[第七列笔记](SevenSpectral.md)中的三个二次因子用在 $V=\binom n7/G$ 上。令 $x=j,y=n-j$。在 $s,t\ge0, s+t\le6$ 的 28 个整数点上，三组直线和三个二次式的消失重数都至少为 22，总次数为 108。由两个二项式系数的进位比较得到
$$
4^{34}V^{22}\le18n^{108},\qquad n^{23}<2^{105}G^{11}\quad(n\ge256).
$$
第二个不等式使用 $n^7\le5475\binom n7$。这两个不等式本身不需要反例假设。

下文设 $n\ge 2^{524288}$ 且第七列有反例。此时 $G=\prod_{p=2,3,5}p^{v_p(G)}$，每个 $p^{v_p(G)}$ 都整除 $P_p$。令 $a_p=\lceil\log_n(P_p^{2400})\rceil$。在[第十列的 Padé 估计](TenMethod.md)基础上，[新的两两比较](../Erdos699/SevenPairSums.lean)给出 $a_p+a_q\le3922$。将上式提升至 2400 次幂，使用 $2^{105\cdot2400}\le n$，得到
$$
n^{55199}<G^{26400},\qquad
n^{12057}<(p^{v_p(G)})^{26400}\le P_p^{26400}.
$$
这里 $12057=55199-11\cdot3922$，所以 $a_p\ge1097$。任意两个幂的乘积大于 $n$，它们不能整除同一项。见 [SevenFactors](../Erdos699/SevenFactors.lean)。

上述比较与下文排除非连续排列的证明共使用 52 个普通估计和 13 个有额外公因子估计的 Padé 构造。[阶乘比引理](../Erdos699/SevenFloorRatio.lean)利用 Legendre 公式和周期性，将对任意素数幂的取整比较归结到一个周期的跳跃点。独立程序复算了 5636 个区间。[增长引理](../Erdos699/SevenRatioGrowth.lean)再将阶乘比下界用于全部足够大的逼近次数。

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

[多项式定义与整除性](../Erdos699/SevenWeighted.lean) 对 28 个点逐个检验。第二行有一个可能变号的因子 $n^2+9n-10xy-10$。当 $t_5$ 为 2 或 3 时用模 5 排除零值，否则 $t_2$ 为 2 或 3，可用模 8 排除零值。[通用比较](../Erdos699/SevenWeightBound.lean) 把常数代价吸收到 24 个指数单位中。[加权上界](../Erdos699/SevenWeightCaps.lean) 包含每一行的六种排列。[SevenFour](../Erdos699/SevenFour.lean) 由此得到 $t_2+t_3+t_5\le4$。此时只剩 $\{0,1,2\}$ 与 $\{0,1,3\}$。

### 排除所有非连续排列

在 28 个点上，先计入坐标直线 $x=s,y=s$、对角线 $x=y$ 和二次曲线 $x^2+y^2-3(x+y)+2=0$ 提供的重数。对尚欠 $r$ 阶的点，逐项检验余因子的 Taylor 展开中所有总次数小于 $r$ 的系数都为零。[整除引理](../Erdos699/SevenTaylor.lean)把这一有限恒等式提升为任意模数的幂整除性。余因子使用非负变量和正的常数项。若要使用对角线，先用[中间两列的定理](../Erdos699/Middle.lean)排除 $2j=n$。

下表的 $D$ 是整个乘积的次数，$W=\sum_p m_{t_p}a_p$。最后一列给出 Lean 证明的统一上界。每一行的上界都严格小于必要下界。

| $(t_2,t_3,t_5)$ | $D$ | $(m_0,\ldots,m_6)$ | $W$ 必须至少为 | $W$ 至多为 |
|---|---:|---|---:|---:|
| $(3,1,0),(3,0,1),(1,3,0)$ | 58 | $25,17,19,10,11,9,7$ | 95976 | 95975 |
| $(1,0,3)$ | 58 | $22,15,19,11,11,9,8$ | 88776 | 88775 |
| $(0,3,1)$ | 79 | $27,22,26,14,15,13,11$ | 117576 | 117575 |
| $(0,1,3)$ | 102 | $32,27,34,18,20,17,14$ | 143976 | 143975 |

前两个乘积在 $(x-8,y-8)$ 下的余因子次数分别为 [15](../Erdos699/SevenJet130.lean)、[20](../Erdos699/SevenJet103.lean)。后两个改用 $(x-8,y-x)$，次数分别为 [30](../Erdos699/SevenJet031.lean)、[42](../Erdos699/SevenJet013.lean)。四个表共核对 $136+231+494+944=1805$ 个系数。将系数和的上界放宽到 $2^{512}$ 后，仍有 $2^{5200\cdot2400}\le n^{24}$，所以原先的 24 个指数单位足够。[六个矛盾](../Erdos699/SevenJetPositions.lean)与[位置分类](../Erdos699/SevenPatterns.lean)合起来得到开头的结论。

### 连续三个位置的联合限制

记 $(a,b,c)=(a_2,a_3,a_5)$。中间的幂整除 $n-1$，两端的幂相乘整除 $n(n-2)$。利用 $(n-1)^2=n(n-2)+1$ 和[整数形式的 Padé 估计](../Erdos699/SevenAP.lean)，按中项的素数分别使用 $16=15+1$、$81=80+1$、$25=24+1$。每行至少一项成立，同一中项对应的各行同时成立。

| 中项素数 | 联合限制 |
|---:|---|
| 2 | $a\le1629$ 或 $b\le1290$ 或 $c\le1891$ |
| 3 | $a\le1741$ 或 $b\le1583$ 或 $c\le1159$ |
| 3 | $a\le1743$ 或 $b\le1574$ 或 $c\le1153$ |
| 3 | $a\le1804$ 或 $b\le1430$ |
| 5 | $a\le1996$ 或 $c\le1545$ |
| 5 | $a\le1715$ 或 $c\le1972$ |

前两条以 3 为中项的比较，在每个逼近块中分别少取 19 个和 22 个因子 2。[通用比较](../Erdos699/TenBound.lean)允许从两个幂中取任意已证实的约数。最后三条各有一个分支与 $a,b,c\ge1097$ 矛盾，表中已去掉。见[六组参数](../Erdos699/SevenAPConstants.lean)和[合并结论](../Erdos699/SevenJoint.lean)。

### 排除连续排列 $(0,1,2)$

现在假设 $P_2\mid n$、$P_3\mid n-1$、$P_5\mid n-2$。由 $n^{55199}<(P_2P_3P_5)^{26400}\le n^{11(a+b+c)}$ 得 $a+b+c\ge5019$。下面从两边估计同一个整数 $W=95a+78b+59c$。

**上界。** 新的比较利用
$$
X=n^2,\qquad Y=(n-2)^2,\qquad X-Y=4(n-1),\qquad 128-125=3.
$$
两端分别提供 $P_2^2$ 和 $P_5^2$，差提供 $P_3$。[第三个 Padé 形式](../Erdos699/SevenSquareForms.lean)保留了这个额外的公因子。[平方差估计](../Erdos699/SevenSquare.lean)的[两组参数](../Erdos699/SevenSquareBounds.lean)分别给出
$$
(a\le1722\ \lor\ b\le781\ \lor\ c\le1984),\qquad
(a\le1734\ \lor\ b\le786\ \lor\ c\le1982).
$$
因为 $b\ge1097$，两行都能去掉中间分支。再加入 [11 条以 3 为中项的联合估计](../Erdos699/SevenAP012.lean)、[两条阶乘比估计](../Erdos699/SevenRatio012.lean)和三个普通估计。[分支证明](../Erdos699/SevenJetCaps012.lean)使用总和下界排除不可能的分支，得到 $W\le405550$。

**下界。** 取 $(m_0,\ldots,m_6)=(95,78,59,65,52,43,37)$，总和为 429。四对直线 $x=s,y=s$（$s=0,1,2,3$）的重数分别为 $37,27,17,6$，共占 174 次。再乘[关于 $x-8,y-x$ 的 86 次多项式](../Erdos699/SevenJet012Data.lean)，得到次数 260 的乘积。余因子的 3828 个系数全为正，系数和小于 $2^{2112}$。当 $7<j\le n/2$ 时，$x=j,y=n-j$ 保证这个乘积为正。

在每个点 $(s,t)$，设尚缺的消失重数为 $r>0$，取 $B=2^{2460}$，将余因子的两个变量代为 $s-8+B^r$ 和 $t-s+B^{r+1}$。Taylor 指标 $(i,j)$ 对应指数 $r(i+j)+j$。总次数小于 $r$ 时，这些指数两两不同且小于 $r^2$，其余指数都至少为 $r^2$。每个有符号 Taylor 系数的绝对值小于 $B$，所以若代入值被 $B^{r^2}$ 整除，最低阶的非零系数将被 $B$ 整除，产生矛盾。[一般引理](../Erdos699/SevenJetPack.lean)和[逐点证明](../Erdos699/SevenJet012.lean)由此验证全部所需重数。独立脚本另行展开了 3834 个 Taylor 系数。

[加权整除比较](../Erdos699/SevenWeightBound.lean)把固定损失控制在 $2^{6800}$ 以内，而 $(2^{6800})^{2400}\le n^{32}$。于是
$$
W\ge(429-260)\cdot2400-32=405568>405550.
$$
[合并上下界](../Erdos699/SevenConsecutive.lean)排除了整个排列，结合有限段可排除任意大小的 $n\equiv352\pmod{1800}$。

### 排除反向排列 $(2,1,0)$

此时 $P_2\mid n-2$、$P_3\mid n-1$、$P_5\mid n$。上一节的 260 次乘积仍适用，交换两端的权重得到
$$
59a+78b+95c\ge405568.
$$
两端的乘积仍是 $n(n-2)$，可以沿用以 3 为中项的联合估计。再对 5 和 3 加一次比较，[层数界](../Erdos699/SevenLevels210.lean)给出 $a\le1789,\ b\le1761,\ c\ge1808$。

**四点比较。** 目标是构造整数 $p,q$，使非零整数 $L=q-(n-1)p$ 同时含有足够多的因子 2、3、5。三个位置 $n-2,n-1,n$ 分别对应 $q-p,q,q+p$。对每个整数 $r\ge1$，取
$$
 A=41r,\quad B=r-1,\quad m=13r,\quad k=29r,\quad
 \alpha=A+\tfrac12,\quad\beta=B+\tfrac12,\quad N=m+k=\alpha+\beta .
$$
定义
$$
 F_{\alpha,\beta,m}(X)=\sum_{j=0}^{m}
 \binom{\alpha}{j}\binom{\beta}{m-j}(1+4X)^j,\qquad
 p=F_{\alpha,\beta,m}(20),\quad q=9^{2A+1-2k}F_{\beta,\alpha,k}(20).
$$
若 $L=0$，就把 $(m,k)$ 换成 $(m+1,k-1)$。[系数恒等式](../Erdos699/SevenFourMatch.lean)给出
$$
 F_{\alpha,\beta,m}(X)\equiv
 (1+4X)^{\alpha-k}F_{\beta,\alpha,k}(X)\pmod{X^{N+1}},
$$
其中半整数幂取截断级数。消去两组恒等式中的公共级数，得到的[行列式](../Erdos699/SevenFourDet.lean)次数至多为 $N+1$，又被 $X^{N+1}$ 整除。代入 $-1/4$ 得非零值，所以行列式是非零单项式，在 20 处也不为零。这保证两组 $L$ 至少一组非零。

把 $(1+4X)^{\alpha-k}$ 截断到 $X^{N+1}$ 项，令 $h$ 为代入 20 后的值，记 $z=9^{2A+1-2k}$。因为 $1+4\cdot20=9^2$，有 $20^{N+2}\mid(h-z)(h+z)$。又有 $h\equiv1$、$z\equiv9\pmod{20}$，故 $h+z$ 恰含一个因子 2，而 $h-z$ 与 5 互素。由此 $4^{N+1}\mid h-z$，$5^{N+1}\mid h+z$。[整性与同余证明](../Erdos699/SevenFourIntegral.lean)对两组近似都给出
$$
 4^{42r+1}\mid q-p,\qquad 9^{24r+1}\mid q,\qquad 5^{42r+1}\mid q+p .
$$
令 $M=2^{84}3^{48}5^{42}$，取[参数表](../Erdos699/SevenFourSharpRows.lean)中的整数 $H$ 和 $r=\lfloor\log_H(5n)\rfloor+1$。若 $a>1460,\ b>1323,\ c>1695$，则三个大素数幂分别含有上式的三个模数，因此 $180M^r\mid L$。另一方面，[两个加权高度界](../Erdos699/SevenFourSharpForms.lean)为
$$
 |p|\le 527\left(\frac{82\cdot13^{41}\cdot81^{13}}{81\cdot9^{28}\cdot4^{13}}\right)^r,\qquad
 |q|\le10\left(\frac{83^{41}}{28}\right)^r .
$$
第一个括号至多为 $M/H$，第二个至多为 $M$。由于 $5n<H^r$，得到 $0<|L|<(527/5+10)M^r<180M^r$，[与整除性矛盾](../Erdos699/SevenFourBound.lean)。已经知道 $c\ge1808$，故必有 $a\le1460$ 或 $b\le1323$。分别使用两两估计，得到 $28a+34b+32c\le160730$。

**插值下界。** 取 $(m_0,\ldots,m_6)=(32,34,28,27,21,18,15)$，总和为 175。四对轴线的重数为 $16,13,9,4$，共占 84 次。[24 次余因子](../Erdos699/SevenJet210.lean)的 325 个系数均为正，28 个格点上需要验证 329 个 Taylor 系数为零。对总次数 108 的乘积应用加权整除比较得到
$$
 28a+34b+32c\ge(175-108)\cdot2400-24=160776>160730.
$$
[两界合并](../Erdos699/SevenReverse.lean)排除了所有 $n\equiv1450\pmod{1800}$。两个以 3 为中项的排列均已排除，故潜在反例必须满足 $n\bmod9\in\{0,2\}$。

### 三个素数幂都超过平方根

用在 $(0,1,2)$ 和 $(2,1,0)$ 上的两个乘积，其格点消失条件与三个小素数的位置无关。改变位置只会重排左边的系数。因此可以把这两个乘积和[第三个乘积](../Erdos699/SevenJet102.lean)同时用于这个阶段的四种排列。令 $a=a_2,b=a_3,c=a_5$，若 $(w_0,w_1,w_2;L)$ 取下列任一行，则
$$
 w_{t_2}a+w_{t_3}b+w_{t_5}c\ge L.
$$

| $w_0$ | $w_1$ | $w_2$ | $L$ |
|---:|---:|---:|---:|
| 95 | 78 | 59 | 405568 |
| 32 | 34 | 28 | 160776 |
| 75 | 72 | 64 | 364776 |

第三个乘积的行重数为 $(75,72,64,59,47,39,32)$，总和为 388。四对直线的重数为 $36,29,20,9$，加上关于 $x-8,y-x$ 的 48 次余因子，总次数为 $188+48=236$。余因子有 1225 个正系数，常数项也为正。Lean 验证了 28 个格点的消失条件与系数和上界 $2^{448}$。因而第三行的右端为 $2400(388-236)-24=364776$。

[新的 Padé 比较](../Erdos699/SevenDynamicAP.lean)允许先合并各块，再对可用的素数幂取整。以 $(1,2,0)$ 为例，若 $a\le1533$，[27 个两两限制](../Erdos699/SevenFloor120.lean)给出 $72a+64b+75c\le364771$，与第三行矛盾。以 5 为中项时，[两端的乘积估计](../Erdos699/SevenMiddleFive.lean)给出 $a\ge1603$。[四种排列的合并证明](../Erdos699/SevenLimits.lean)得到
$$
 a\ge1534,\quad b\ge1250,\quad c\ge1206,\quad a+b+c\ge5101,\quad a+c\ge2935.
$$
由上取整的定义，$P_p^{2400}>n^{a_p-1}$。三个幂均严格大于 $\sqrt n$。因此只要 $n,n-1,n-2$ 中有一个数不含这么大的 2、3 或 5 的幂，[原来的素数结论](../Erdos699/SevenReduction.lean)就对这一行的全部合法 $j$ 成立。这些界约束的是 $P_p$，不能直接把它们代入 $G$ 的素数幂部分。

### 排除排列 $(2,0,1)$

这一排列对应 $n\equiv1026\pmod{1800}$。它把 5 放在 $n-1$，把 2 和 3 分别放在 $n-2$ 与 $n$。[证明入口](../Erdos699/SevenOrder201.lean) 用有限段得到的 $n\ge 2^{332200004}$，随后对全部更大的行号作统一估计。

令 $d=10^6$，$a,b,c$ 分别为 $\lceil\log_n(P_p^d)\rceil$，其中 $p=2,3,5$。把已经验证的 260 次多项式按这个排列代入[加权下界](../Erdos699/SevenForestWeight.lean)，得到
$$
59a+95b+78c\ge168999975.
$$
另一方面，令 $(A,B,C)=(a-1,b-1,c-1)$。按 [Plasma AI 的联合余因子思路](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete)，对两项之差和 $(n-1)^2-n(n-2)=1$ 使用 [Padé 比较](../Erdos699/SevenJointPade.lean)，保留三个素数各自可用的幂次。得到 [25 条截断和上界](../Erdos699/SevenJoint201Rows.lean)。例如第一条为
$$
\min(B,703212)+\min(C,722469)<1424787.
$$
[消元证书](../Erdos699/SevenForest201.lean) 把各项最小值展开成分支，共 308 个分支节点和 1441 个叶节点。每个叶节点都用非负整数线性组合导出矛盾。[通用检查器](../Erdos699/SevenForest.lean) 证明了分支覆盖性和叶节点的推理规则。

其中 24 条估计需要非平凡的公因子下界，按比例与置换合并成 20 组。这里用加权阶乘比直接证明下界。具体地，固定一个方向 $(x,y,z)$，令 $N=(x+y+z)r$。每个素数幂 $q=p^e$ 若满足
$$
\lfloor N/q\rfloor-\lfloor xr/q\rfloor-\lfloor yr/q\rfloor-\lfloor zr/q\rfloor=2,
$$
就给乘积贡献一个 $p$。记所得乘积为 $U$。[进位引理](../Erdos699/SevenPrimeMass.lean) 证明 $U$ 整除两个 Padé 形式各自乘以 $yr+1$ 后的值，同时处理第二个次数增加一的情形。

为下界估计 $\log U$，用有理频率的取整函数线性组合从下方估计上述事件的指示函数。正负两组的加权斜率相等。最后一个截点之前，[跳点引理](../Erdos699/SevenFloorSweep.lean) 将所有可能的 $N/q$ 归约到有限组有理数。[分块核验](../Erdos699/SevenFloorPackedSound.lean) 逐段证明这些比较，并证明各段拼接覆盖所需区间。截点之后用取整误差的统一上界，代价由 $\operatorname{lcm}(1,\ldots,m)\le4^m$ [控制](../Erdos699/SevenMassLCM.lean)。

按 $\log p$ 求和后，取整函数给出阶乘的对数。相等的斜率消去主项中的 $N\log N$，余项由[阶乘估计](../Erdos699/SevenLogFactorial.lean)和[有理对数界](../Erdos699/SevenEntropy.lean)控制。[统一下界](../Erdos699/SevenAnalytic.lean) 对每个 $r\ge t$ 证明 $(yr+1)L^r\le U$。例如[方向 $(1,2,2)$](../Erdos699/SevenGcd1_2_2.lean) 取 $(x,y,z)=(18,36,36)$、$t=1450456$、$L=16270975$。因此这里的有限核验对行号和 Padé 指数都没有设置上限。

### 排除 $(1,2,0)$

沿用上一节的 $a,b,c$。对这个排列，先前的 236 次插值和[新的 302 次插值](../Erdos699/SevenJet120A.lean)分别给出
$$
72a+64b+75c\ge151999975,\qquad
82a+72b+118c\ge197999900.
$$
第二个多项式包含 200 次坐标直线因子。剩余的 102 次多项式在 $X=x-8,Y=y-x$ 中有 5356 个正系数。由于 $x=j\ge8$ 且 $y=n-j\ge x$，它的值严格为正。Lean 在 28 个格点核验了所需的 5351 个低阶 Taylor 系数。

[31 条联合估计](../Erdos699/SevenJoint120Rows.lean)中，11 条直接使用公因子 1，另 20 条用上节的进位估计。其中 6 条复用已经证明的方向，另外 14 条按比例和置换合并为 13 组。为验证较长的区间，[分段引理](../Erdos699/SevenFloorBridge.lean)在前段核验所有跳点，随后在每一小段上分别用右端点控制正项、左端点控制负项和补偿项。最后一段之后用总斜率相等给出统一界。这覆盖所有素数幂及所有允许的逼近阶数。

[消元证书](../Erdos699/SevenForest120.lean)有 580 个分支节点和 3205 个叶节点。它与两个插值下界矛盾，从而[排除整个排列](../Erdos699/SevenOrder120.lean)，即所有 $n\equiv425\pmod{1800}$ 的合法行。

### 排除 $(1,0,2)$

[第一张插值表](../Erdos699/SevenJet102.lean)和[新的多项式对](../Erdos699/SevenJet102B.lean)给出
$$
72a+75b+64c\ge151999975,\qquad
136a+180b+118c\ge316999900.
$$
第二个不等式用到两个 145 次多项式 $P,Q$。二者乘上相同的 336 次坐标直线因子后，总次数都是 481，七行的消失阶依次为 $180,136,118,120,96,80,68$。在 $X=j-8$、$Y=n-2j$ 上，两个变量都非负。存在三次多项式 $U,V$，使 $UP+VQ$ 的全部 11,175 个系数严格为正。因此在每个合法点都能选出一个非零的 $P$ 或 $Q$。次数上界只计入所选的多项式和坐标因子。[独立复核脚本](../scripts/verify_seven_102pair.py)检查两个多项式的 21,474 个低阶泰勒系数。

[25 条联合估计](../Erdos699/SevenJoint102Rows.lean)中有九组新方向。为控制公因子估计的误差，[阶乘界](../Erdos699/SevenSharpEntropy.lean)按每个阶乘的实际自变量分别估计，[最小公倍数界](../Erdos699/SevenChebyshev.lean)利用周期 210 的恒等式和递推，给出 $\log\operatorname{lcm}(1,\ldots,x)\le(8/5)x\log 2$。对同斜率的两项，[打包比较](../Erdos699/SevenFloorFast3.lean)只需限制每一位上两个数之差的大小。上述等式和不等式均在 Lean 中证明。

[消元证书](../Erdos699/SevenForest102.lean)含 211 个分支节点和 942 个叶节点。两个下界与 25 条估计不相容，故[排除整个排列](../Erdos699/SevenOrder102.lean)。此前奇数行只能满足此排列，因此第七列的所有奇数行均成立。

### 最后一个排列的行号下界

排列 $(0,2,1)$ 给出 $2^{d_2}\mid n$，$3^{d_3}\mid n-2$，$5^{d_5}\mid n-1$。由[已有峰值下界](../Erdos699/SevenLimits.lean)可先推出 $n$ 为偶数，继而得到
$$
(2^{d_2})^{2400}>n^{1602},\quad
(3^{d_3})^{2400}>n^{1249},\quad
(5^{d_5})^{2400}>n^{1216}.
$$
若 $n\ge2^a$，利用 $3^5\le2^8$ 和 $5^3\le2^7$，分别取 $2400e\le1602a$、$3840g\le1249a$、$5600f\le1216a$，就可将上面三个整除式的指数降到 $e,g,f$。

| 已证指数 $a$ | 新指数 $b$ | $e$ | $g$ | $f$ |
|---:|---:|---:|---:|---:|
| 332200004 | 550000000 | 220000000 | 107000000 | 72000000 |
| 550000000 | 900000000 | 360000000 | 175000000 | 118000000 |

每一行都求出一个自然数 $q$。内核检查 $q<3^g5^f$、$2^b\le q2^e$，并检查 $q2^e$ 除以 $3^g$ 余 2、除以 $5^f$ 余 1。于是 $q2^e$ 是 $n$ 模 $2^e3^g5^f$ 的最小非负代表元，从而 $2^b\le q2^e\le n$。[代表元引理](../Erdos699/SevenCRTBridge.lean)给出这一推理，[两段合并](../Erdos699/SevenCRT021.lean)只使用先前的全局下界和峰值估计。

[拼接定理](../Erdos699/SevenReduction.lean)将行号下界用于全部剩余行。再由 $10^{301}<2^{1000}$ 得到十进制范围 $n\le 10^{270900000}$ 内的结论。现在对下界以上的全部行号统一处理。

### 排除最后的排列 $(0,2,1)$

此时 $P_2\mid n$、$P_3\mid n-2$、$P_5\mid n-1$。仍用 $d=10^6$，令 $a,b,c$ 依次表示 $P_2,P_3,P_5$ 对应的向上取整层数。将 [236 次乘积](../Erdos699/SevenJet102.lean)与[960 次乘积](../Erdos699/SevenJet021F.lean)用于这一排列，得到
$$
75a+64b+72c\ge151999994,\qquad
344a+242b+288c\ge638999968.
$$

第二个乘积的七行重数为 $(344,288,242,239,192,160,134)$，总和为 1599。两组坐标直线的重数均为 $(144,109,73,31)$，总次数为 714。剩下的 246 次多项式写在 $X=j-8,Y=n-2j$ 上。它有 30,628 个正整数系数，系数和不超过 $2^{5471}$。两个变量都非负，常数项严格为正，所以多项式在整个取值范围内严格为正。

对于 $s,t\ge0$ 且 $s+t\le6$ 的每一个格点，令 $r=m_{s+t}-u_s-u_t$，其中 $u_s$ 为对应的直线重数，超出列表时取零。28 个格点中有 26 个满足 $r>0$。在这些点上将余因子平移到 $(s-8,t-s)$，证明总次数小于 $r$ 的 30,637 个 Taylor 系数均为零。[分块求值](../Erdos699/SevenJetChunks.lean)用整数记录中间值，Lean 内核验证每个相邻块的等式。[整除性和大小比较](../Erdos699/SevenJointExclude021.lean)对所有 $n\ge2^{900000000}$ 给出上式，第二个右端为 $10^6(1599-960)-32$。

[48 条联合估计](../Erdos699/SevenJoint021Rows.lean)包含 26 条两两估计和 22 条等差数列估计。后者利用 $(n-1)^2-n(n-2)=1$。其中 38 条需要非平凡公因子下界，复用一组原有方向，另证 37 组。新的取整比较包含 80,017 个有理频率，分为 675 个精细区间和 498 个粗区间。[压缩计算的正确性](../Erdos699/SevenFloorFast6.lean)和取整函数的分段性质把这些检查提升为全范围不等式。

为控制尾项，令 $\psi(v)=\log\operatorname{lcm}(1,\ldots,v)$。在 $v\le8192$ 上直接检验，此后用周期为 210 的阶乘比得到
$$
\psi(v)\le\psi(\lfloor v/6\rfloor)+\frac{39}{25}\frac56 v\log2.
$$
[强归纳](../Erdos699/SevenSharp39.lean)给出对所有 $v$ 成立的 $\psi(v)\le(39/25)v\log2$。

[消元树](../Erdos699/SevenForest021.lean)以 $(a-1,b-1,c-1)$ 为变量，将各项最小值展开。全树有 714 个分支节点、3,911 个叶节点。每个叶节点都由非负整数线性组合得到矛盾。于是[最后的排列不可能出现](../Erdos699/SevenOrder021.lean)。将它与前五个排列的排除结果合并，[第七列定理](../Erdos699/SevenClosure.lean)即得。

### 附录　早期阶段的行距估计

设 $n<m$ 为两行反例，$X,Y,Z$ 分别为两行在 2、3、5 处较小的素数幂。它们两两互素。记 $x,y,z$ 为 $n$ 行的三个幂，$x',y',z'$ 为 $m$ 行的三个幂。

两行奇偶性相同时，中项的素数相同，两个端点保持原位置或互换。因此 $XYZ$ 整除 $m-n$ 或 $m+n-2$。若有两个较小幂来自一行，利用总层数下界并扣除第三个幂至多 2400 层，这两个幂的乘积的 2400 次方大于该行号的 2699 次方。三个较小幂全来自同一行时直接用总层数。于是
$$
 (XYZ)^{2400}>n^{5098}\quad\text{或}\quad
 (XYZ)^{2400}>n^{2699}m^{1205}.
$$

任意两行都有 $XZ\le2m$。这是因为 2 和 5 的位置始终相邻，两行对应位置的和或差有一个共同值。由 $X^{2400}>n^{1533}$ 和 $Z^{2400}>n^{1205}$ 先得 $m>4n$。设两行在 2 和 3 处的位置分别为 $(u,v)$ 和 $(s,t)$。$XY$ 整除[行列式](../Erdos699/SevenDeterminant.lean)
$$
 (n-u)(m-t)-(n-v)(m-s)=m(v-u)+n(s-t)+ut-vs.
$$
因 $u\ne v$ 且四个位置都在 0 到 2 之间，行列式非零，绝对值至多 $4m$。所以 $XY\le4m$。

若 $X=x'$，则 $(XZ)^{2400}>n^{1205}m^{1533}$。若 $X=x$ 且 $Y=y'$ 或 $Z=z'$，则对应的两幂乘积的 2400 次方大于 $n^{1533}m^{1205}$。最后若三个幂都来自 $n$，由 $(xyz)^{2400}>n^{5098}$ 和 $x^{2400}>n^{1533}$，两个乘积 $xy,xz$ 至少有一个的 2400 次方大于 $n^{3001}$。

上述各式都形如 $n^u m^v<(4m)^{2400}$。设 $D=\max(n,m-n)$，由 $m\le2D$ 和 $n\ge 2^{524288}$ 可吸收常数，得到 $n^{u-1}<D^{2400-v}$。因此只要 $q\le p$ 且 $p(2400-v)\le q(u-1)$，就有 $n^p<(m-n)^q$。[行距证明](../Erdos699/SevenSeparation.lean)对任意两行取 $(p,q)=(5,4)$，同奇偶时取 $(21,10)$。[计数证明](../Erdos699/SevenSpacing.lean)随后按奇偶性分组，每组在 $[N,N^2]$ 内至多一行。

## 独立复核

可分别运行以下独立复算。Lean 证明不依赖脚本的输出。

```sh
python3 -I -B scripts/verify_seven.py Erdos699
python3 -I -B scripts/verify_seven_weights.py Erdos699
python3 -I -B scripts/verify_seven_ratio.py Erdos699
python3 -I -B scripts/verify_seven_jet_caps58.py Erdos699
python3 -I -B scripts/verify_seven_jets.py Erdos699
python3 -I -B scripts/verify_seven_skew.py Erdos699
python3 -I -B scripts/verify_seven_ap.py Erdos699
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
python3 -I -B scripts/verify_seven_ap_barrier.py Erdos699
```

[公开的第七列计算辅助证明](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete) 另有联合余因子估计与大规模数值证书。这里的 Lean 证明逐项验证所用整数证书，未使用谱高度预印本。[方法限制](SevenBarrier.md) 解释了为什么只使用最初十个两两估计时，仅提高多项式次数仍会遇到困难。[连续位置的障碍](SevenAPBarrier.md) 对当时剩下的四种排列检查了 81 条两两限制和各自适用的联合限制，并给出同一个满足旧限制的抽象层数向量。新的[两两估计](../Erdos699/SevenTightRefined.lean)已排除这个向量。两个说明中的 Bézout 论证均未在 Lean 中形式化。
