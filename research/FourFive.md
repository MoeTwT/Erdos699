# 第 4、5 列的统一有限检查

本笔记及其[整数验证器](verify_four_five.py)不依赖谱高度预印本。第 4、5 列在所有 $n<2^{16\,000\,000}$ 上的排除使用 Lean 已证的[行号整除条件](RowMethod.md)和下面的中国剩余定理筛选。新有限计算尚未形式化为 Lean。

## 1. 反例必须给出的两个大幂

设 $i\in\{4,5\}$、$i<j\le n/2$，且没有素数 $p\ge i$ 同时整除 $\binom ni$ 和 $\binom nj$。记 $V$ 为 $\binom ni$ 除尽 $2,3$ 后的正整数，置

$$
 m_p=\max_{0\le t<i}v_p(n-t),\qquad W=2^{m_2}3^{m_3}.
$$

Legendre 公式中每一层的贡献至多为 1，且有贡献时有一项 $n-t$ 被相应素数幂整除。故 $\binom ni\le WV$。由 $\gcd(V,\binom nj)=1$ 及二项式乘积恒等式得 $V\mid\binom ji$。

置 $x=j,y=n-j$。若 $p^e\parallel V$，恰有一个 $0\le t<i$ 满足 $p^e\mid n-t$。当 $p=i=5$ 时，分母去掉了一层，实际上有 $5^{e+1}\mid n-t$。由 $p\nmid\binom nj$ 和 Lucas 定理可知 $s=x\bmod p^e\le t$ 且 $y\bmod p^e=t-s$。

第 4 列取

$$
 F=(xy)^3((x-1)(y-1))^2((n-1)(n-2)-xy)(n-2)^2(n-3)^3.
$$

在 $0\le s\le t\le3$ 的十个点 $(s,t-s)$ 上逐一代入，消失因子的总重数至少为 6。由 $xy\le n^2/4$、$(x-1)(y-1)\le n^2/4$ 以及 $0<(n-1)(n-2)-xy<n^2$，得 $2^{10} V^6\le2^{10}F\le n^{17}$。

第 5 列取

$$
 F=\prod_{a=0}^2[(x-a)(y-a)(n-4+a)]^{3-a}.
$$

每个点的重数至少为 $(3-s)_++(3-t+s)_++(t-1)_+\ge5$。故 $2^{12} V^5\le2^{12}F\le n^{18}$。

当 $n\ge256$ 时，结合 $\binom ni\ge (1-(i-1)/256)^i n^i/i!$，两列都给出

$$
                       W>2^{-3} n^{7/6}.                               \tag{1}
$$

第 5 列在合并常数前的指数为 $5-18/5=7/5$，可用 $n^{7/30}\ge256^{7/30}$。验证器将所有分数指数清除后用整数比较常数。

## 2. 行与列的检查

已有 Lean 定理 `Erdos699.Row.four` 给出 $32\mid n$ 或 $81\mid n$，而 `Erdos699.Row.five` 给出 $16\mid n$ 或 $27\mid n$。程序对 $n<2^{24}$ 的每个符合者进行检查，后续各区间同样使用这一筛选。

设 $g_0$ 为从 $n$ 除尽 $2,3$ 后的整数。第 4 列置 $g=g_0$，第 5 列置 $g=g_0/\gcd(g_0,5)$。由上文 $t=0$ 处的素数幂条件得 $g\mid j$。只需枚举 $j=gk$ 且 $i<gk\le n/2$。对中间区间中列数较多的候选行，再取一个经试除确认的素数 $p>i$，满足 $p\mid n-t$，$1\le t<i$。于是 $p\nmid g$，且 $k\equiv s g^{-1}\pmod p$，$0\le s\le t$。找不到这种素数时枚举全部 $k$。试除上限仅影响速度，不影响覆盖性。

先用第 1 节的 $V$ 次幂上界，再对余下的每个允许列检查 $V\mid\binom ji$。若仍有小区间中的候选，则直接检查 $\gcd(V,\binom nj)=1$。中间区间若仍有候选，程序将报错。程序对过大的行也设置了报错分支，防止误将未检验的行算作通过。

## 3. 中国剩余定理区间

从 $L=24$ 起检查 $2^L\le n<2^U$。置

$$
 M=\lfloor 7L/6\rfloor-3,\quad U=\min(M,\lfloor13L/12\rfloor),
 \quad e=\begin{cases}0&L<700,\\24&L\ge700,\end{cases}
 \qquad h=M-U-e+1.
$$

因为 $3^{m_3}\le n$，由 (1) 得 $\lfloor L/6\rfloor-3\le m_2<U$。从左端起每 $h$ 个指数组成一组。若本组起点为 $r$，则 $r\le m_2\le r+h-1$，所以

$$
 2^{m_2}\ge2^r,\qquad 3^{m_3}\ge2^{M-r-h+1}=2^{U+e-r}.
$$

取 $B=2^r$ 以及最小的 $3$ 次幂 $A\ge 2^{U+e-r}$。两模数互素且 $AB\ge2^{U+e}$。必有 $n\equiv a\pmod B$，$n\equiv c\pmod A$，其中 $a,c\in\{0,1,2,3,4\}$。写 $n=c+Ak$，便有

$$
 0\le k<B,\qquad k\equiv(a-c)A^{-1}\pmod B.
$$

$e=0$ 时枚举全部 25 对位置，检查处于区间内的候选行。$e=24$ 时，$k$ 还满足 $0<k<2^{r-24}$。程序核验模逆元，并检查 $d=1,2,3,4$ 时 $\pm d A^{-1}$ 的最小非负剩余均不小于 $2^{r-24}$，零差也不可能。每个区间检查完后令 $L\gets U$，直到覆盖目标指数。

## 4. 复算

使用 Python 3.9 或更新版本，在开启断言的情况下运行 `python3 verify_four_five.py`。支持纯 Python 整数，建议安装 `gmpy2` 加快大整数模逆运算。

使用 Python 3.14.5 和 gmpy2 2.3.2 得到下列输出。行数按 $(n,i)$ 计数。

```text
Small ranges: 2356058 rows and 13005359 columns.
Medium cutoff 711 bits, 2371388 row-index pairs and 13111546 columns.
All ranges: 174 bands, 2467 modular inverses, cutoff 16955902 bits.
```
