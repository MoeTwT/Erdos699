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
