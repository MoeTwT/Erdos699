# 三阶问题中偶分母有理斜率的 $9/11$ 次幂界

设 $3<j\le n/2$，且 $\binom n3$ 与 $\binom nj$ 没有公共奇素因子。
取自然数 $a,q$ 满足 $2a\le q$，其中 $a$ 奇、$q$ 偶，不必约分。则

$$
 n\ge 2^{151}q^{60}
 \quad\Longrightarrow\quad
 n^9 < 2^{53}q\,|qj-an|^{11}. \tag{1}
$$

若 $p$ 是整除 $\binom n3$ 的奇素数，$P=p^k$，
$q=\lfloor n/P\rfloor$ 偶且 $a=\lfloor j/P\rfloor$ 奇，则由 Lucas 条件
$j\bmod P\le n\bmod P$ 得 $|qj-an|\le q(n\bmod P)$。在 (1) 的行号范围内有

$$
 n^9<2^{53}q^{12}(n\bmod P)^{11}. \tag{2}
$$

这两条结论分别是 `Erdos699I3.i3_even_slope` 和 `Erdos699I3.i3_even_digit`。
它们对固定偶分母将非中心斜率的距离指数提高到 $9/11$。对增长的分母，需要同时检查行号门槛及右端的分母因子。中心斜率已有更强的 $5/6$ 次幂界。

## 多项式与两个整除条件

写 $q=2m$，令

$$
 b=m-a,\quad z=n-2,\quad x=2mj-a(n-1)-m,\quad
 u=x^2-m^2,\quad f=(x-b)\big((x-b)^2-4m^2\big).
$$

三阶整除条件给出 $n-1\mid3j(j-1)$ 和 $n-2\mid j(j-1)(j-2)$。
因此 $1+z\mid3u$ 及 $z\mid f$。后一条用到
$x-b=2m(j-1)-az$。

`CubicEvenPoly.lean` 的 `terms` 表定义一个有 31 项的整系数多项式 $R$。
每项由下式给出，其中 $H$ 是次数 $6-h-e$ 的齐次二元多项式。

$$
 H(b^2,m^2)(bx)^e u^h(1+z)^{6-h} z^i.
$$

表中依次列出 $i,h,e$ 与 $H$ 的系数，按第一变元的降幂排序。
由 $1+z\mid3u$ 立即得 $(1+z)^6\mid3^6R$。
另一方面，把 $R$ 按 $z$ 展开，前四个系数分别为
$f^4, f^3F_1, f^2F_2, f F_3$。三个整系数多项式 $F_i$ 和这些恒等式的证明都在同一源文件中。
由 $z\mid f$ 及 $\gcd(z,1+z)=1$ 可知

$$
 (1+z)^6 z^4\mid 3^6 R. \tag{3}
$$

表的构造方法是把每一项赋予次数 $\ell=2h+e$ 和 $k=i+6-h$，
在 $\ell\le11$、$4\ell+5k\le49$ 的项与 $u^6$ 中寻找线性组合。
令其前四个系数满足上述消失条件，再把 $u^6$ 的系数固定为一。
证明只依赖已列出的整数恒等式。

## 非零性

由既有的 `i3_two_power`，有 $128\mid n$，从而 $z\equiv-2\pmod{128}$ 且
$x+b=2mj-an$ 为偶数。设 $x=2t-b$。直接展开，系数逐项满足

$$
 R(m,b,2t-b,-2)\equiv64(m-b)^{12}\pmod{128}.
$$

源文件中 `parityIdentity` 给出差除以 128 的整系数多项式。
因 $m-b=a$ 为奇数，$R$ 模 128 的余数是 64，特别地 $R\ne0$。

## 大小估计

令 $X=\max(m,|x|)$、$B=\max(X^5,m^5n^4)$。有 $X\le mn$ 和 $|u|\le X^2$。
每项的绝对值至多为该项 $H$ 的系数绝对值之和乘以

$$
 W_{\ell,k}=m^{12-\ell}X^\ell n^k.
$$

若 $\ell\le11$ 且 $4\ell+5k\le49$，则
$W_{\ell,k}^5\le m^5(X^5)^\ell(m^5n^4)^{11-\ell}n^5\le m^5B^{11}n^5$。
唯一的例外 $W_{12,0}=X^{12}$ 由 $X\le mn$ 降到 $W_{11,1}$。
取这些 $W_{\ell,k}$ 的最大值 $W$。表中全部系数绝对值之和为 $3784149$。
由 (3) 和非零性得

$$
 n^{10}\le 2^{10}(1+z)^6z^4\le 2^{10}3^6\cdot3784149W
 \le2^{42}W,\qquad n^{45}\le2^{210}m^5B^{11}.
$$

故 $n\le2^{210}m^{60}$ 或 $n^9\le2^{42}mX^{11}$。
在 (1) 的行号范围内 $n\ge2^{211}m^{60}$，排除了第一种情形。
又 $X\le |qj-an|+m$，若 $|qj-an|\le m$，则 $n^9\le2^{53}m^{12}$，矛盾。
所以 $X<2|qj-an|$，即得 (1)。

## 形式化范围与参考

`CubicEvenPoly.lean` 验证系数、整除性及非零性，
`CubicEvenHeight.lean` 验证大小估计，
`CubicEvenSlope.lean` 把它们接到三阶原题与 Lucas 条件上。
该结果延续了 `research/CubicFarey.md` 对有理斜率的研究。
[Plasma AI 的三阶研究指南](https://erdosproblems.ai/wiki/research/erdos_699/remaining/index_three)
总结了端点整除与固定边缘区、中心区的相关工作。
本文没有证明任意三阶列均有公共奇素因子。
