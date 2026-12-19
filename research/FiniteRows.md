# 第 4 列起的统一有限范围

**验证方式**　结合现有 Lean 定理和独立整数检查，第 699 题对 $i\ge4$、$n<2^{16\,000\,000}$ 的所有允许下标成立。这里没有使用谱高度定理，新增的有限计算尚未在 Lean 中形式化。此结论保留 $n$ 的上界。

| 列 | 依据 |
|---|---|
| 4、5 | [两个大幂与列筛选](FourFive.md) |
| 6 | [第 6 列笔记的第 1、2 节](SixSpectral.md) |
| 7 | [第 7 列笔记的第 1、3 节](SevenSpectral.md) 及本页下方的延伸检查 |
| 8 | [第 8 列笔记的第 1、3、4 节](IndexEight.md) 及本页下方的延伸检查 |
| 9、14 | [Lean 的初始区间](NineMethod.md)及本页下方的延伸检查 |
| 10 至 13、15 及以上 | [Lean 定理 `Erdos699.covered_columns`](../Erdos699/Reduction.lean) |

## 延伸区间的统一原则

设 $W$ 为各小素数 $p<i$ 在 $n,n-1,\ldots,n-i+1$ 中达到的最高幂之积。若发生反例，以下下界均由各篇笔记中的整数乘积和 Legendre 公式推出。

* 第 7 列由[三个二次因子](SevenSpectral.md)得到 $W>2^{-13}n^{23/11}$。
* 第 8、9 列对 $n\ge2^{8192}$ 都有 $W>2^{-10}n^{19/8}$。第 8 列的常数实际为 $2^{-9}$，第 9 列由[整数估计 (1)](NineSpectral.md)有 $W\ge9^{-9}n^{27/10}$。
* 第 14 列有 $W\ge14^{-14}n^{61/14}>2^{-56}n^{61/14}$，见同一整数估计。

将选中幂按大小排列，记最大、次大为 $P,Q$。在 $2^L\le n<2^U$ 内，对每种情况选出 $u,v$ 使 $P\ge2^u,Q\ge2^v$。

| 列和条件 | $u$ | $v$ |
|---|---:|---:|
| 7 | $\lfloor(23L-143)/33\rfloor$ | $\lfloor(12L-143)/22\rfloor$ |
| 8、9，$P<2^{27L/40}$ | $\lfloor(17L-100)/30\rfloor$ | 同左 |
| 8、9，$P\ge2^{27L/40}$ | $\lfloor27L/40\rfloor$ | $\lfloor(11L-80)/24\rfloor$ |
| 14 | $\lfloor(47L-784)/70\rfloor$ | 同左 |

第 7 列利用 $P^3\ge W$ 与 $Q^2\ge W/n$。第 8、9 列的两行分别利用 $Q^3\ge W/P$ 与 $Q^3\ge W/n$。第 14 列利用 $Q^5\ge W/n$。第 7 列从 $L=2\,000\,000$ 开始，其他组从 $L=8192$ 开始，取本组 $u+v$ 的最小值减 26 为 $U$。

对每种情况枚举最大和次大幂所属的素数对 $(p,q)$，$u=v$ 时只须枚举无序对。取最小的 $p$ 次幂 $A\ge2^u$ 及最小的 $q$ 次幂 $B\ge2^v$。若发生反例则 $n=a+Ak$，$n\equiv c\pmod B$，其中 $a,c$ 均落在 $0,\ldots,i-1$。因 $0<k<2^{U-u}<B$，必须有非零差 $c-a$ 且

$$
 k\equiv(c-a)A^{-1}\pmod B.
$$

[独立程序](verify_large_rows.py)核验模逆元，并检查所有允许非零差产生的最小非负剩余都不小于 $2^{U-u}$。每次令 $L\gets U$，重复直至覆盖目标指数。第 8、9 列合并检查时取较宽的九个位置。

## 复算

运行 `python3 verify_large_rows.py` 可检查本页延伸区间。各篇笔记给出其余区间的独立验证程序。建议安装 `gmpy2` 加快大整数模逆运算。

使用 Python 3.14.5 和 gmpy2 2.3.2 分别运行 `python3 verify_large_rows.py 7`、`python3 verify_large_rows.py 89`、`python3 verify_large_rows.py 14`，输出如下。

```text
Group 7: 10 CRT bands, 60 modular inverses, cutoff 17526658 bits.
Group 89: 61 CRT bands, 1098 modular inverses, cutoff 16430942 bits.
Group 14: 26 CRT bands, 390 modular inverses, cutoff 17159654 bits.
```
