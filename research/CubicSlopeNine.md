# 三阶问题中一般有理斜率的整数消元

假设 $3<j\le n/2$，且 $\binom n3$ 与 $\binom nj$ 没有公共奇素因子。取任意自然数 $q,a$，满足 $q\ge1$ 及 $2a\le q$。记 $\Delta=|qj-an|$。已验证的结论为

| 适用范围 | 行号条件 | 必要不等式 | Lean 定理 |
|---|---|---|---|
| 任意斜率 | $n\ge2^{212}q^{60}$ | $n^4<2^{64}q\Delta^5$ | i3_slope_four_fifths |
| 任意斜率 | $n\ge2^{212}q^{60}$ | $n^9<2^{67}q\Delta^{11}$ | i3_slope_nine_elevenths |
| 偶分母、奇分子 | $n\ge2^{151}q^{60}$ | $n^9<2^{53}q\Delta^{11}$ | i3_even_slope |
| $a/q=1/3$，取 $a=1,q=3$ | $n\ge2^{307}$ | $n^9<2^{67}\Delta^{11}$ | i3_third_slope |

前两条不要求分数约分。对整除 $\binom n3$ 的奇素数 $p$ 和 $P=p^k\le n$，取 $q=\lfloor n/P\rfloor$、$a=\lfloor j/P\rfloor$。由 Lucas 条件有 $j\bmod P\le n\bmod P$，从而 $\Delta\le q(n\bmod P)$。前两条的相应推论为 i3_digit_four_fifths 与 i3_digit_nine_elevenths。

这些界适用于无穷多个行号。门槛随分母增长，尚不能覆盖每一列。

## 两次精确消元

令 $m=q$，$b=m-2a$，$D=n-1$，$z=n-2$，$x=2(qj-an)-b$，$T=D^3z^2$。令 $R$ 为 CubicEvenSlope.md 所述 31 项多项式，使用这里的 $m,b,x,z$ 代入。相当于在该文的定义里把原分子、分母同时加倍。

由三阶两侧的整除条件，
$D\mid 3(x^2-m^2)$ 及 $z\mid(x-b)((x-b)^2-4m^2)$。已有多项式高度估计说明，若第二行不等式失败，则 $R=0$。另有较小的整系数多项式 $S$ 满足 $T\mid27S$，其显式表达式见 CubicSlopeAux.lean。定义

$$
\begin{aligned}
 A_0&=132b^4-19b^2m^2-m^4,\\
 B_0&=(b^2-m^2)(4b^2-m^2)(9b^2-m^2)^2,\\
 L_0&=1512b^4-62b^2m^2+14m^4,\\
 K_0&=28512b^8-25272b^6m^2+6488b^4m^4-520b^2m^6+8m^8,\\
 A&=S^2+72b^2 A_0ST-2304b^4 B_0T^2,\\
 B&=3S^2-24b^2 L_0ST+576b^4 K_0T^2,\\
 H&=xA+3bDR,\qquad H_1=xH,\qquad H_2=12bDH+x^2B.
\end{aligned}
$$

把 $H_1,H_2$ 展成表项 $C(b^2,m^2)(bx)^e(x^2-m^2)^hD^k$，分别得到 51、53 项。两张表的恒等式都由 Lean 的环运算核验。写 $\ell=2h+e$。每一项的大小不超过其系数绝对值之和乘 $m^{14-\ell}|x|^\ell D^k$。每张表的全部系数绝对值之和小于 $2^{31}$。各项的次数满足以下四种情形之一。

- $\ell=0$ 且 $k\le11$。
- $\ell=1$ 且 $k\le10$。
- $\ell=14$ 且 $k=0$。
- $2\le\ell\le13$ 且 $4(\ell-2)+5k\le49$。

由反设、较早的 i3_rational_bound 与行号门槛，$X=|x|$ 满足
$D^2\le8X^3$、$2^{42}mX^{11}\le D^9$、$2^{210}m^{60}\le D$。前三种情形可直接代入。最后一种写 $r=\ell-2$、$v=110-9r-11k$，则 $11-r\le5v$。由于 $(2^{42}m^{12})^5\le D$，有

$$
 (2^{42}m^{12-r}X^rD^k)^{11}
 =(2^{42}m^{12})^{11-r}(2^{42}mX^{11})^r D^{11k}
 \le D^{v+9r+11k}=D^{110}.
$$

统一得到

$$
 2^{42}m^{14-\ell}X^\ell D^k\le X^2D^{10}.
$$

当 $R=0$ 时 $x^2T^2\mid729H_1$。由上界与 $D^4\le2z^4$ 得 $H_1=0$，所以 $A=H=0$。再由 $x^2T^2\mid729H_2$ 得 $H_2=0$，所以 $B=0$。这里不需要实数近似。

若 $b>0$ 且 $5b\ne m$，用 $B-3A$ 消去 $S^2$。将所得一次式代回 $A$，再约去非零因子，得到

$$
 (4b^2-m^2)^2(9b^2-m^2)(25b^2-9m^2)=0.
$$

故只需处理 $1/2,1/4,1/3,1/5,2/5$。其中中心和四分之一由 i3_even_slope 处理。

## 三分之一

当 $m=3,b=1$，$R$ 分解为三次式的平方乘以六次式。这个三次式的零点包含 [Plasma AI 所讨论的三阶标号曲线](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_label_families)。CubicThreeCurve.lean 使用直接的整数商证明，不需要参数化。奇数部分的整除性给出 $n=2^h$。再以 $k=3j(j-1)/(n-1)$ 代入，得到 $n\equiv19\pmod{27}$，因而 $n\equiv8\pmod{73}$。模 73 代入曲线无解。

CubicThreeSextic.lean 以三阶两侧的商排除六次式。若六次式为零，模 3 强制 $n\equiv j\equiv1\pmod3$，且 $s=j(j-1)/(n-1)$ 为整数。将 $s$ 代入得

$$
 D^2 L + 27D M + 729 j(s^2-s-1)=0,\qquad
 L\equiv1,\quad M\equiv-(s+1)\pmod3 .
$$

配方后，$M^2-4Lj(s^2-s-1)$ 必为整数平方，但模 3 余 2。两个因子的排除都没有行号门槛。

## 五分之一与五分之二

当 $m=5$，$A=B=0$ 强制 $S/(-64T)$ 在 $b=3$ 时为 $432$，在 $b=1$ 时为 $63$ 或 $-1152$。三个等式分别给出整系数五次式 $F,G,K$，见 CubicFifthBase.lean。它们在 $(n,j)=(0,0)$ 的常数项为 $96,972,-128$。利用 $n$ 的活跃奇数部分整除 $j$，写 $n=2^h u$，则 $F,K$ 的 $u$ 只能是 $1,3$，而 $G$ 的 $u$ 只能是 $1,3,9,27,81,243$。

模 5 可知 $n\equiv r$，其中 $r=1,2$。设 $y=n-r$。以 $3j(j-1)/y$ 或 $j(j-1)(j-2)/y$ 的整数商消元后，方程为

$$
 y L +5^e U V=0,\qquad U W=y k,\qquad 5\nmid L .
$$

$r=1,2$ 时分别有 $e=2,3$。将第一式乘 $W$ 并约去 $y$ 得 $5^e\mid W$，而第一式同时给出 $5^e\mid y$。将二者代回，约去 $5^e$ 并模 25 化简。下表为 CubicFifthLocal.lean 中的结果。

| 曲线 | $r=1$ 时 $n\bmod625$ | $r=2$ 时 $n\bmod3125$ |
|---|---:|---:|
| $F$ | 601 | 2002 |
| $G$ | 51 | 2252 |
| $K$ | 326 | 502 |

上表与 $u$ 限制把 $h$ 分成 20 个同余类，每类包含无穷多个指数。CubicFifthPower.lean 与 CubicFifthCases.lean 在其中 19 类上进一步细分指数周期，对每一小类给出一个辅助模数，使相应五次式模该数没有列变量的根。Lean 内核检查完整周期和完整余数集。

最后一类是 $F=0$，$u=3$ 且 $h\equiv2494\pmod{2500}$。写 $n=48t^5$，则 $t\ge11$。令

$$
 W=9(5j-n+1),\qquad Q=432t^4+144t^3+60t^2+16t+27 .
$$

CubicFifthRoot.lean 将 $9^5 F$ 写成关于 $W$ 的五次式。若 $W\le0$，代入 $n=-W/9+6+v$，其中 $v=5j-5\ge0$，直接展开得正值。在正半轴除以 $W^5$ 后单调递减。在 $Q-1$ 和 $Q$ 两处的值分别严格为正和严格为负，平移 $t$ 后由多项式各项的符号直接验证。因此整数 $W$ 不可能为根。

CubicFifths.lean 汇合三个五次曲线的排除，给出 i3_slope_nine_elevenths 和 i3_digit_nine_elevenths。整个推导使用精确整数运算。
