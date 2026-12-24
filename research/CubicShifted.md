# 三阶反例的移位商、判别式与行余数

固定 $3<j\le n/2$，假设 $\binom n3$ 和 $\binom nj$ 没有公共奇素因子。
下文的 $G=\gcd(n,j)$ 和 $D=\gcd(n,j^2-1)$ 都是下标的公因数。
所有结论都是必要条件，不能从满足它们推出反例存在。

## 移位三次式的两个系数

设 $B=\gcd((n-2)/2,j-1)$，$A=(n-2)/(2B)$。
[T-Julsgaard 的商式研究](https://github.com/T-Julsgaard/Erdos699/blob/a6a6f8e6e1d8f19ac1a161ed72c8b08bfddc6dc8/research/cubic-quotients.md)
中的式 (19) 至 (25) 启发了以下构造。在 [CubicShifted](../Erdos699/CubicShifted.lean) 中，
将 $j(n-j)/(n-1)$ 写成 $AK/L$，$L$ 取 $1$ 或 $3$。
选取 $L=3$ 时，$3\mid n-1$ 且 $3\nmid K$。令 $Y=K+LB$，则有正整数 $V$ 满足

$$
L(j-1)(n-j-1)=(n-1)VB^2,\quad nK=2(VB^3+Y),
\quad 2K<LB,\quad 4VB^2<Ln.
$$

**$V/Y$ 不可能是有理数的立方。**
若它是既约分数 $a/b$ 的立方，取正整数 $t$ 使 $V=ta^3$、$Y=tb^3$。
因为 $B$ 是奇数，$aB,b$ 至少一个为奇数，因而
$(aB)^2-aBb+b^2$ 为奇数。写 $n=2^hu$，$u$ 为奇数，则

$$
2^h\mid 2t(aB+b).
$$

另一方面，利用已证的奇因子界与 $n>10^{20}$，得到 $100000n^2<(2^h)^3$。
由 $Y<5B$、$VB^2<n$ 和 $B^2<n$ 可得
$(2t(aB+b))^3<100000n^2$，产生矛盾。
[完整证明](../Erdos699/CubicShiftedCube.lean)包括约分、消去奇因子和全部大小估计。

## 为什么最大公因数界能进一步缩小

由 $j^2-1+(j-1)(n-j-1)=n(j-1)$ 和 $\gcd(B,n)=1$ 得 $D\mid V$。
行恒等式给出 $D\mid 2Y$。因 $2D<20B<2^h$，仍有 $4D\mid n$，故 $D\mid Y$。
写 $V=Dw,Y=Dz$。若 $w$ 偶，则 $2D$ 同时整除 $n$ 和 $j^2-1$，
与 $D$ 的定义矛盾。行恒等式再给出 $z$ 为奇数。

上述非立方结论排除 $w=z$，所以 $wz^2\ge3$。
当 $L=3$ 时，行恒等式模 $3$ 还排除 $3\mid w$，因此 $wz^2\ge5$。
相乘 $4VB^2<Ln$ 和 $(2Y)^2<(3LB)^2$ 并约去 $B^2$ 得

$$
16D^3wz^2<9L^3n.
$$

[这就证明](../Erdos699/CubicShiftedBound.lean) $80D^3<243n$，并在 $3\nmid n-1$ 时得到 $16D^3<3n$。
[另一个移位商估计](../Erdos699/CubicOrder.lean)给出
$16T^6u^3<81n$，其中 $T$ 是 $j$ 的任意二次幂因子，$u$ 是 $n$ 的任意奇因子。
[进一步追踪奇数商](../Erdos699/CubicOrderBoundary.lean)排除最小的两个乘积，
把这个不等式加强为 $80T^6u^3<81n$。

## 直接用行号和列号进行检验

记 $m=n/2$，$J=j(n-j)$，$R=9j^4\bmod(2n)$。同时有

$$
\begin{aligned}
(9j^4+9mj^2(j-1)(5j+1))\bmod m^2 &= R,\\
(n-1)^2(n-2)R+18J^2 &= 9n(n-1)J,\\
0<8R &<9n,\qquad G^3\mid R.
\end{aligned}
$$

推导见 [CubicRowResidue](../Erdos699/CubicRowResidue.lean)
和 [CubicFourthRemainder](../Erdos699/CubicFourthRemainder.lean)。
在[联立平方条件](../Erdos699/CubicSharpResidue.lean)中，用 $D_0$ 表示第二个平方根。
令 $P=G^2X$，$R_0=G^3D_0$，$b=G^2a$。有
$P-3j^2=2m(P-3j)$、$b+R_0=3P$、$R_0+mb=P^2$。
将第一式代入另两式，保留模 $m^2$ 的项，即得到第一行左式与 $R_0$ 同余。
又 $4\mid j^2(j-1)(5j+1)$ 且 $4\mid m$，因此 $R_0\equiv9j^4\pmod{2n}$。
由 $0<8R_0<9n$ 同时得到两个模数下的确切余数。

另外，写 $n=2GH$，当 $G\ge5$ 时 $a/G$ 是 $X^2/H$ 的连分数收敛分数。
证明使用严格界 $0<X^2/H-a/G<9/(4G^3)$，包括分母未约分的情况。

## 判别式下界与奇因子

[单位分解和模周期](CubicUnits.md)排除 $229,469,568$。
[下一段的分类](../Erdos699/CubicHessianNext.lean)先用
$k^2\le e$、$4k^3=p^2+27ea^2$、$p>0$ 得 $27a^2<4k$。
故若 $e<1016$，只需 $k<32$ 和 $a\in\{1,2\}$。再用无有理根条件、模八条件、
判别式 $592$ 的 Hessian 全偶性和 $784=2^4\cdot7^2$ 的单素数限制，先留下 $621,733,813,837,961,973$。
若 $e\equiv13\pmod{16}$，由 $Z\equiv1\pmod8$ 可知
$Z(Z^2+3e)\equiv8\pmod{16}$，与它是模 $64$ 的平方相矛盾。于是

$$
e\ge837,\qquad e<1016\ \Longrightarrow\ e\in\{837,961\}.
$$

这是必要候选表，其中每个值能否出现仍需单独研究。若 $G$ 是奇数，则 $8\mid e$，
所以上表全部排除。由 $n=Gd2^a$、$d\in\{1,3\}$ 和 $16e(Gd)^4<27n$，
[归并定理](../Erdos699/CubicHessianLow.lean)给出

$$
13392G^4<27n,\qquad 16256u^4<27n\quad(u\mid n,\ u\text{ 为奇数}).
$$

后一式在 $G$ 偶时使用 $2u\mid Gd$。这里的有限枚举只作用于已经证明有界的参数，
没有给 $n$、$j$ 或单位群的指数设置上限。

## 判别式的奇部

若 $e=2^h v$ 且 $v$ 是小于 $127$ 的奇数，可根据 $h$ 的奇偶性除去最大的允许二次幂平方。
[约化后的分类](../Erdos699/CubicDyadicClasses.lean)只留下 $316\cdot4^k$ 和 $568\cdot4^k$。
后者的[全指数排除](../Erdos699/CubicU568Family.lean)对所有 $k\ge0$ 生效。
因此奇部要么等于 $79$，要么至少为 $127$。前一个分支还要求 $e=316\cdot4^k$。
