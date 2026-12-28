# Erdős 699 仓库交叉核查

2026 年 12 月 24 日核查了截图中的七项。以下链接固定到所读版本，便于比较后续变化。
这里记录的是各项证明或计算的适用范围。本项目的 Lean 定理不假定外部计算正确。

| 仓库 | 核查结果及用途 |
|---|---|
| [T-Julsgaard/Erdos699](https://github.com/T-Julsgaard/Erdos699/blob/a6a6f8e6e1d8f19ac1a161ed72c8b08bfddc6dc8/research/cubic-quotients.md) | 移位商和正多项式是这次最直接的输入。沿着式 (19) 至 (25)，在 Lean 中重新构造整数商，再利用本项目已有的奇因子估计排除有理立方分支，得到 [三阶新限制](CubicShifted.md)。 |
| [MoeTwT/Erdos699](https://github.com/MoeTwT/Erdos699/tree/1c2ccab8d3bcbe5fecccc916da3836a080c70242) | 本项目核查前的版本。旧地址 MoeTwT/mathtest 指向同一个仓库。以前的平方条件与二元三次式约化可以保留同一个向量，此处用这个联系同时筛选指数。 |
| [dionyziuz/erdos699-palomar](https://github.com/dionyziuz/erdos699-palomar/tree/640f81b33625a15a8f2565f0fe176281bc2d2b8f) | 15 项部分结果。特别比较了 $96\mid n$ 下的三个余数组和中间组的平方整除条件。对应本项目的 $B^2\mid(j-1)(n-j-1)$。 |
| [Paulee314/erdos699](https://github.com/Paulee314/erdos699/tree/0fecf61037555dd952aa384a6763952a0259b0ea) | 作者报告搜索到 $n<2\,199\,024\,000\,000$，另用光滑数筛选覆盖 $j\le4\cdot10^9$。核对了搜索与数位筛选的分工。本次未重跑整段搜索，也未在证明中引用其输出。 |
| [kingsgold/erdos699-formal-verification](https://github.com/kingsgold/erdos699-formal-verification/tree/1a52d2fabe275550208f9372610e13f5bf171316) | 多素数幂的联合周期是有用的思路。其[尾部证书](https://github.com/kingsgold/erdos699-formal-verification/blob/1a52d2fabe275550208f9372610e13f5bf171316/lean4/Erdos699R15/Erdos699R15/TailCertsR15.lean)中汇总最小列号的定理接收分项界作为输入。三阶只有素数 2 小于下标，因此本项目转而对三次环中的范数二元素和两个单位联立取周期。 |
| [Paulee314/erdos699-lean](https://github.com/Paulee314/erdos699-lean/tree/b45542b556275d0dbcd9275ca9b4b341d0f47337/Erdos699) | $n\le j^2$ 以及三阶推导已在先前版本中使用并注明来源。另行核查了带有外部计算输入的排除结果，未将这些输入加入项目。 |
| [PalomarArchive 保存版](https://github.com/PalomarArchive/dionyziuz--erdos699-palomar--45b9d62a1b59/tree/8a1043056234e718dc6bb0dc78b150e09b7a8eb8) | 与上面 dionyziuz 版本逐文件比较，除 README 外文件内容一致，按同一份证明计。 |

同时复查了[原题](https://www.erdosproblems.com/699)、[讨论区](https://www.erdosproblems.com/forum/thread/699)
及[公开成果汇总](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0699/claims)。
在本次查到的资料中，未发现对原命题的完整证明或反例。
外部手稿、计算验证和本仓库在 Lean 中无条件证明的范围可能不同。

## 扩展搜索

同日用带连字符的 `erdos-699` 及题号描述又找到七项。下面区分原题所需的公共素因子、
两项二项式的最大公因数，以及搜索程序报告的有限结论。

| 仓库 | 交叉核查 |
|---|---|
| [arshad3e/erdos-699-index-3](https://github.com/arshad3e/erdos-699-index-3/blob/4aeea26a23bcfc5eeb54d11247fbb6c90242ed29/lean/Erdos699/Shape.lean) | Shaik 的 `gcd_bound` 对一般三阶下标成立，`shape` 限制反例行。作者[另行报告](https://github.com/arshad3e/erdos-699-index-3/blob/4aeea26a23bcfc5eeb54d11247fbb6c90242ed29/results/i3_lean_rows_3p3e24_SUMMARY.txt)搜索至 $3.3\cdot10^{24}$。我们核对了 18 段日志中的行数合计 13,370,396，未重跑搜索。受其行条件启发，下面直接推导同时整除三数的二次幂。 |
| [rolottr/erdos-699-binomial-gcd](https://github.com/rolottr/erdos-699-binomial-gcd/tree/705854a60331a4473ab7fcef8b96ec779df2c1bb) | 核对了三阶中心区、参数三次曲线和 $4\nmid n$ 的证明范围。本项目已有[中心区定理](../Erdos699/CubicCenter.lean)和[整条三次曲线的排除](../Erdos699/CubicThreeCurve.lean)。其原题等价归约仍保留未覆盖部分。 |
| [AIignment/erdos-699-general-proof](https://github.com/AIignment/erdos-699-general-proof/tree/4db1ec085508ba933614565c95965d64cb52ba30) | 尽管任务页标记完成，[组装稿正文](https://agi.alignment.id/api/v1/s/sub_a47e59e30e2c0c73)列出五项待证条件。[三阶稿](https://agi.alignment.id/api/v1/s/sub_d0dab42a78b0776e)仍保留多个分圆因子同时分拆的情形。[项目数据](https://agi.alignment.id/api/v1/p/erdos-699-general-proof)把这些提交列为自行验收。 |
| [zpx320/erdos-699](https://github.com/zpx320/erdos-699/tree/fcc5e1a9ce9307a59f6701a2963b192e9bd5255b) | 有效有限性给出行号上界。旧稿的 Lean 定理把外部估计作为输入，尚未从头证明这些输入或排空界内所有可能的行。 |
| [kingsgold/erdos-699-binomial-gcd](https://github.com/kingsgold/erdos-699-binomial-gcd/tree/b214274b9791bb09f49ad828542a715705c718f3) | 与截图中的同作者仓库不同。列出了多种计算证书和小下标限制，包括三阶反例要求 $2^{47}\mid n$。本项目已有[无行号上限的 $2^{54}\mid n$](../Erdos699/CubicFrontier.lean)。 |
| [Beltran12138/erdos-699-i3](https://github.com/Beltran12138/erdos-699-i3/tree/f82375a5b747c17e5104e812624372191faf8904) | 三阶行号中的二次幂至少为常数乘 $n^{2/3}$，并报告了有限检验。文中的整除性猜想仍须证明。 |
| [dcanter64/erdos-699](https://github.com/dcanter64/erdos-699/tree/625f4558d357047e710ab49bafdcff37cd821153) | 固定下标对的筛选、计算证书与部分未排除区域。各项有不同的依赖与上限。 |

## JSP-000569 与 Erdős 699

2026 年 12 月 28 日，按[奖项目录](https://github.com/TheJustinSunPrize/awards/blob/fd8fa66abb4e21df828fdebc25298e9ad75521bd/problems/catalog-0501-0600.md#JSP-000569)的题意逐项核对了[搜索结果](https://github.com/TheJustinSunPrize/awards/pulls?q=JSP-000569)。奖项编号与 Erdős 题号使用两套编号。我们比较的是引用源码中的定理及其假设，没有把目录标签、PR 状态或外部计算当作证明。

| PR | 实际内容 | 与本项目的关系 |
|---|---|---|
| [#5094](https://github.com/TheJustinSunPrize/awards/pull/5094) | [固定版本的证明](https://github.com/xccElephant/justin-sun-prize-lean/blob/36c356983c53bfd9ceec618f58107942b9afbcb1/JspBounties/Erdos699.lean#L77-L160)给出一般的非互素性、$i\le2$ 及附条件的素因子转移。作者撤回了完整证明声明，[维护者按部分结果关闭](https://github.com/TheJustinSunPrize/awards/pull/5094#issuecomment-6332595270)。 | 对应范围已覆盖。下文给出按幂次推广的判据。 |
| [#5173](https://github.com/TheJustinSunPrize/awards/pull/5173)、[#4268](https://github.com/TheJustinSunPrize/awards/pull/4268) | 都指向同一份 [Erdős 569 的图论证明](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos569.lean#L96)。 | [审查意见](https://github.com/TheJustinSunPrize/awards/pull/5173#issuecomment-6517335522)指出了题号错配。 |
| [#5633](https://github.com/TheJustinSunPrize/awards/pull/5633) | JSP-000459，奇圈的 Ramsey 数。 | 同属 Erdős 569。 |
| [#3580](https://github.com/TheJustinSunPrize/awards/pull/3580) | [八条算术事实](https://github.com/dcdreamy-code/awards/blob/97db761e259d9b6ac5a1d9ccef0cc32fc69fc1cb/submissions/JSP-000569/Erdos569.lean)涉及五个具体素数、和、积及余数。 | 没有关于二项式系数的定理。 |
| [#589](https://github.com/TheJustinSunPrize/awards/pull/589) | 对奇素数 $p$，证明 $\gcd(\binom{2p}1,\binom{2p}p)=2$。 | 这是 Erdős 698 的等号例，固定 $i=1$。 |

### 从一个素数到连续多次进位

核查时，作者[默认分支的同名文件](https://github.com/xccElephant/justin-sun-prize-lean/blob/master/JspBounties/Erdos699.lean)与 PR 固定版本的内容一致。

[#5094 的转移引理](https://github.com/xccElephant/justin-sun-prize-lean/blob/36c356983c53bfd9ceec618f58107942b9afbcb1/JspBounties/Erdos699.lean#L111-L160)假设 $p>j$ 且 $p\mid\binom ni$。由本库已有的 [choose_dvd_gcd_mul](../Erdos699/LeeBasic.lean) 也能得到该结论，因为 $p$ 不整除 $\binom ji$。[Small](../Erdos699/Small.lean) 已证明 $i\le2$ 和一般的公共素因子存在性，[window](../Erdos699/OmaDigits.lean) 处理 $(n-i,n]$ 中有素数的情形，[twelve_mul](../Erdos699/OmaBand.lean) 覆盖全部合法相邻列。该 PR 另列的四个三元组针对严格不等式 $p>i$。它们的最大公因数依次为 $12,8,36,1080$，均满足原题的 $p\ge i$。

本库的 [common_prime_power_band](../Erdos699/PrimePowerWindow.lean) 不要求 $p>j$。设 $p$ 为素数，$i\le j\le n$，$b,e$ 为自然数，则

$$
j<p^{b+1},\quad n\bmod p^e<i
\quad\Longrightarrow\quad
p^{\max(e-b,0)}\mid\gcd\left(\binom ni,\binom nj\right).
$$

对每个 $b<r\le e$ 和 $i\le k\le j$，有 $n\bmod p^r<i\le k=k\bmod p^r$。因此在 $k+(n-k)$ 中，这些位次各有一次进位。用 Kummer 公式计数即可。若 $p\ge i$ 且 $e>b$，便得到原题的见证。例如取 $n=2663=2\cdot11^3+1$、$i=8$、$j=99$，取 $b=1$ 即得公因子 $11^2$，尽管 $11<99$。

### 八个位置的素因子计数

下面是用本库已有位置估计独立得到的推论。记 $\omega(x)$ 为不同素因子的个数，并令

$$
q_t(K)=\frac{n-t}{\gcd(n-t,210^K)},\qquad 0\le t<8.
$$

若 $i=8$ 有反例，则对每个 $K<1\,500\,007$，都有 [$\omega(q_t(K))\ge2$](../Erdos699/EightStripped.lean)。在四个小素数所占的位置上，一份小素因子仍会保留，另有一个大于 7 的素因子。其余位置[各有两个不同的大素因子](../Erdos699/EightUnoccupied.lean)。当 $K\ge2$ 时，不同位置的商两两互素。否则某个大于 7 的素数或某个至少为 $2^3$ 的素数幂会整除两位置之差，而这个非零差的绝对值至多为 7。

因此，任取位置子集 $S$，若对所有 $t\in S$ 都有 $n-t\mid210^K m$ 且 $m>0$，则 $\omega(m)\ge2\lvert S\rvert$。当 $K<2$ 时可先把指数增至 2。用 $8!\mid210^7$ 补偿分母，得到[二项式系数的判据](../Erdos699/EightStrippedSubsets.lean)

$$
\omega\left(\frac{\binom n8}{\gcd(\binom n8,210^K)}\right)\ge16
\qquad(0\le K<1\,500\,000).
$$

这里的 16 包括剩余的小素因子。[另一个下界](../Erdos699/EightTwelveFactors.lean)只数大于 7 的素因子，至少有 12 个。任一必要条件失败都可排除该行的八阶反例，结合七阶及九阶以上的结论即得该行所有合法的 $i\ge7$。这些判据没有单独排除某个指定排列。

## Martini v0.6.1 的三个行族

2026 年 12 月 28 日，[独立复核报告](https://erdosproblemaday.com/submission/3xfdgf)把 Nicolas Fernando Martini 的 v0.6.1 标为 VERIFIED。报告针对提交 `255cacf`，列出 6,719 个构建任务、49 条对照定理和 69 个参与语句比较的常量。结论仅限所检查的命题。这里没有将对方的验证结果用作前提。

以下令 $p\ge5$ 为素数，$e\ge1$，且 $P=p^e$。[三条公开命题](https://github.com/rolottr/erdos-699-binomial-gcd/blob/v0.6.1/Solution.lean#L332-L349)都量化了该列的所有合法 $j$。本库的[同名推论](../Erdos699/MartiniRows.lean)保持这些条件，直接调用此前的 Lean 定理。

| 下标 | 行号条件 | 本库的推导 |
|---|---|---|
| $i=4$ | $n=2P+t$，$0\le t<4$ | [quartic_prime_power_rows](../Erdos699/QuarticRows.lean) 取系数 2 |
| $i=4$ | $n=3P+t$，$0\le t<4$ | 同一定理取系数 3 |
| $i=3$ | $n=CP$，$4\mid C$，$4C\le P$ | $P$ 为奇数，$27C\le24144P^3$，应用 [cubic_odd_factor_row](../Erdos699/RowComparison.lean) |

第三条可覆盖一些 16 的倍数。单独假设 $16\mid n$ 不足以套用该行族。

## 同时整除三个数的二次幂

记 $B=\gcd(\binom n3,\binom nj)$，$G=\gcd(n,j)$。
Shaik 证明了 $16(n-1)^3\le27B^4$，对所有 $3<j\le n/2$ 都成立。
下面的[新推论](../Erdos699/CubicCommonPower.lean)只对假设的三阶反例使用判别式界。
它不以外部搜索、外部定理或素数表为前提。

[归一化](../Erdos699/CubicHessianFloor.lean)给出 $n=Gd\,2^a$ 和 $24144(Gd)^4<27n$。
由 $n\mid j\binom nj$，约去 $G$ 后有 $n/G\mid\binom nj$。
又 $n\mid 3\binom n3$，所以同一个 $2^a$ 同时整除 $n$ 和 $B$，并且

$$
24144n^3<27(2^a)^4\le27B^4.
$$

用已证的 $n>10^{20}$ 得 $a\ge53$。再写 $G=2^s v$，$v$ 为奇数。
由于 $j/G$ 为奇数，任意 $2^t\mid j$ 都有 $t\le s$。
将 $2^s\mid j$ 和奇因子 $vd\mid n$ 代入[移位商界](../Erdos699/CubicOrderBoundary.lean)，得
$80(2^s)^6(vd)^3<81n$。两边乘以 $(2^a)^3$ 并约去 $n$ 后得到

$$
80(2^t)^3n^2\le80(2^s)^3n^2<81(2^a)^3.
$$

由 $80\cdot10^{40}>81\cdot2^{132}$ 可知 $a\ge t+45$。
最后 $2^t\mid G$，故 $2^{t+53}\mid n$ 且 $2^{2t+45}\mid n$，同时 $2^{t+45}\mid B$。
定理 `i3_gcd_test` 的结论直接给出门槛为 $3$ 的公共素因子，只需上述任一必要条件不成立。
