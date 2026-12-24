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
[进一步追踪奇数商](../Erdos699/CubicOrderBoundary.lean)排除乘积 $1$，并在两个需要更强估计的分支中排除乘积 $3$，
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

将 $n/G$ 写成 $d2^a$，其中 $d\in\{1,3\}$、$a\ge36$。
归一化二元三次式的判别式为 $e$，末项系数为 $-2^a$，末项 Hessian 系数为 $Z$。
[单位分解和模周期](CubicUnits.md)排除了六个族 $E\cdot4^r$，其中
$E\in\{229,316,469,568,837,961\}$，$r$ 为任意非负整数。

[约化后的分类](../Erdos699/CubicHessianNext.lean)用正整数 $k,b,p$ 满足的条件
$k^2\le e$ 和 $4k^3=p^2+27eb^2$ 得到 $27b^2<4k$。
这里的 $b$ 是约化后三次式的首项系数的绝对值。
若 $e<1016$，则 $k<32$ 且 $b\in\{1,2\}$。排除 $229,469,568$ 后，
再用无有理根条件、模八条件、判别式 $592$ 的 Hessian 全偶性
和 $784=2^4\cdot7^2$ 的单素数限制，只留下 $621,733,813,837,961,973$。
若 $e\equiv13\pmod{16}$，由 $Z\equiv1\pmod8$ 可知
$Z(Z^2+3e)\equiv8\pmod{16}$，与它是模 $64$ 的平方相矛盾。
这去掉 $621,733,813,973$，剩下的 $837,961$ 属于上述六族。因此 $e\ge1016$。

原始判别式还满足 $e+3\equiv3G^2\pmod8$。若 $G$ 为奇数，便有 $8\mid e$。
若 $4\mid G$，则 $e\equiv5\pmod{16}$，利用
[同一个约化向量的奇偶性](../Erdos699/CubicOddDiscriminants.lean)
可得 $e\ge1509$。关键是 $k,b$ 都为偶数时，约化三次式的第二项系数也为偶数，因而 $4\mid p$。
若 $G\equiv2\pmod4$，则 $e\equiv1\pmod8$。平方条件排除 $e\equiv9\pmod{16}$。
[对另一类的证明](../Erdos699/CubicSplitSquare.lean)表明，若此时 $e<3969$，
则 $k<63$，且 $b$ 必为偶数，故 $b=2$。整除条件和无有理根条件只留下已经排除的 $961$。

[保留末项的进一步下降](CubicMarked.md)排除了 $1016,1304,1384$，并证明剩余的原始判别式都满足 $e\ge1509$。
由 $16e(Gd)^4<27n$ 及每个奇因子 $u\mid n$ 都整除 $Gd$，
[归并定理](../Erdos699/CubicHessianFloor.lean)给出

$$
24144G^4<27n,\qquad 24144u^4<27n.
$$

若 $G\equiv2\pmod4$，第一式中的常数还可换成 $63504$。
这些都是必要条件，未断言下界可以取到。

## 判别式的奇部

设 $e=E\cdot4^r$，$E\equiv0,1\pmod4$。下降后仍可使用同一个 $Z$，
但第二个平方条件中的线性项为 $12E\cdot4^r Z$，所以不能直接套用原始判别式的全部下界。
[下降后的统一估计](../Erdos699/CubicDyadicLower.lean)给出 $E\ge621$、
$E\ne837$，若 $4\mid E$ 则 $E\ge892$，若 $8\mid E$ 则 $E\ge1016$，
若 $E\equiv1\pmod8$ 则 $E\ge1849$。

写 $e=2^h v$，$v$ 为奇数。由于 $e\equiv0,1\pmod4$，$h$ 为奇数时必有 $h\ge3$，
取 $E=8v$ 得 $v\ge127$。若 $h$ 为偶数且 $v\equiv3\pmod4$，取 $E=4v$ 得 $v\ge223$。
若 $h$ 为偶数且 $v\equiv1\pmod4$，可取 $E=v$，从而 $v\ge621$，
并在 $v\equiv1\pmod8$ 时有 $v\ge1849$。这里没有给 $h$、$n$ 或 $j$ 设置上限。

## 列号的二次幂因子为何能再收紧五倍

取 $T$ 为整除 $j$ 的最大二次幂。因 $j/G$ 为奇数，可写 $G=Tv$，其中 $v$ 为奇数。
对任意奇因子 $u\mid n$，有 $u\mid G$，或 $u\mid3G$ 且 $3\mid n,\ 3\nmid j$。
若 $T<16$，用 $G\ge4096$ 时的 $T^3\le G$ 和 $1232G^4<27n$，
或 $G<4096$ 时的 $n>10^{20}$，都得到 $80(GT)^3<3n$。以下设 $T\ge16$。

沿用 $A,B$，把两个商统一写成
$AK_0=3j(n-j)/(n-1)=3+V_0B^2$。
[列号的赋值估计](../Erdos699/CubicOrder.lean)构造正整数
$W=9A-(3B-K_0)V_0$，满足 $16K_0W<81n$。
若 $3\mid n-1$ 取 $m=1$，否则取 $m=3$，并令 $h=3/m$。
[追踪整除性](../Erdos699/CubicOrderBoundary.lean)可写成

$$
K_0=mG^2r,\qquad W=m^2GT^3w,\qquad H=\frac{n}{2GT^3}.
$$

由 $2G^2\le2K_0<3B$ 和列号估计 $B<9H$ 得 $H>18v^2$。
又 $n/G=d2^a$，所以 $8\mid H$ 且 $H$ 的奇部为 $1$ 或 $3$。
由 $W<9A$ 得 $B<h^2H$。在
$B^2W=AK_0^2+(AB+1)(9B-3K_0)$ 中用 $AB+1=GT^3H$ 消去 $A$，得到

$$
wB^3+v^3r^2=H\bigl(G^4r^2-hG^2rB+h^2B^2\bigr),
\qquad 16m^3(GT)^3rw<81n.
$$

因 $j/G$ 和 $(n-j)/G$ 都是奇数，第一个商给出 $r$ 为奇数，上式模二再给出 $w$ 为奇数。
若 $rw=1$，则 $H\mid B^3+v^3$。因 $B^2-Bv+v^2$ 为奇数，且模三时立方与原数同余，
有 $B+v=kH$，其中 $1\le k\le h^2$。代回得
$k(B^2-Bv+v^2)=G^4-hG^2B+h^2B^2$。
模八时 $B\equiv-v$，故 $3k\equiv1\pmod8$。这排除了 $h=1$，而 $h=3$ 时只能有 $k=3$，
上式模三又给出 $3\mid G$，与 $3\mid n-1$ 矛盾。

还要在两个分支排除 $rw=3$。若 $m=1$，则 $3\nmid ABG$。
由 $AK_0=3+V_0B^2$ 和 $W$ 的定义，$3\mid K_0W$ 会迫使 $3\mid K_0$、$3\mid V_0$、
$9\mid W$，故 $27\mid rw$。若 $3\mid n$ 且 $3\nmid j$，则 $3\nmid ABG$，
第一个商给出 $9\nmid K_0$，而 $3\mid(j-1)(n-j-1)$ 给出 $9\mid V_0$。
此时 $W\equiv9A\pmod{27}$，所以 $3\nmid rw$。

这两个分支都有 $rw\ge5$。其余情形有 $m=3$、$u\mid G$，用 $rw\ge3$ 即可。
由于 $u\nmid G$ 时 $Tu\le3G$，因子 $m^3=27$ 恰好补偿这一步。
于是 $80T^6u^3<81n$，对整除 $j$ 的任意更小二次幂也成立。

## 奇数乘积模八、模九的联立限制

继续取 $G=Tv$，$T$ 为二次幂，$v$ 为奇数。当 $3\mid n-1$ 时取 $m=1$，否则取 $m=3$。
记 $R=rw$。由 [CubicOrderResidue](../Erdos699/CubicOrderResidue.lean)，即使 $T<16$ 也有

$$
3\le R,\qquad R\equiv3mv\pmod8,\qquad16m^3(GT)^3R<81n.
$$

具体地，$H=n/(2GT^3)$ 在 $T<16$ 时仍为八的倍数，因为 $n/G=d2^a$ 且 $a\ge36$。
将 $K_0=mG^2r$、$W=m^2GT^3w$ 代入 $B^2W$ 的恒等式，除以 $GT^3$ 后模八得到
$w\equiv Av$。又因 $j/G,(n-j)/G$ 是和为八的倍数的两个奇数，
$3j(n-j)=(n-1)AK_0$ 两边除以 $G^2$ 后给出 $Amr\equiv3\pmod8$，从而得到 $R$ 的同余。

当 $m=1$ 时，若 $3\mid K_0$，则 $3\mid V_0$、$9\mid W$，故 $27\mid R$。
否则令 $M=AB$、$P=AK_0$、$F=K_0W$。由 $n-1\mid j(j-1)(j-2)$
和 $3j(n-j)=(n-1)P$ 得 $3\mid P(j-2)$，故 $j\equiv n-j\equiv2\pmod3$。
于是 $M\equiv1\pmod3$ 且 $(2M+1)P\equiv3\pmod9$。再用恒等式

$$
M^2F+3MP^2+3P^2=9M^2P+9MP+P^3
$$

得到 $(n,F)\bmod 9$ 只可能为 $(4,4)$ 或 $(7,5)$。由于 $F=T^6v^3R$，
可以用 $v^3R$ 代替 $F$。这与模八条件合并后，$v\equiv1,3,5,7\pmod8$
分别给出 $R\ge27,41,23,5$。最后一类若要有 $R=5$，还必须满足 $n+3v\equiv1\pmod9$。
特别地，若 $9\mid n-1$，则 $R\ge27$。

当 $m=3$ 时，即使 $8\nmid G$ 也能排除 $R=1$。否则 $B<H$ 且 $v<B$，
利用立方和分解得到 $H=B+v$。将它代回已除去幂因子的恒等式，得到
$(G^2-v)(B-G^2-v)=0$。由于 $B>2G^2$ 且 $v\le G$，只可能有 $G=v=T=1$，
这又给出 $A=1$、$V_0=0$，矛盾。

若 $3\mid n$ 且 $3\nmid j$，写 $k=K_0/3$、$u_0=V_0/3$、$W'=W/9$。
由 $3\mid(j-1)(n-j-1)$ 得 $3\mid u_0$，由 $Ak=1+u_0B^2$ 和 $AB\equiv-1\pmod3$
得 $3\mid k+B$。所以

$$
T^6v^3R=kW'=1+u_0\big((k+B)^2-3kB\big)\equiv1\pmod9.
$$

奇数 $R\ge3$ 且 $R\equiv\pm1\pmod9$，故 $R\ge17$。若 $v=1$，则 $R\equiv1\pmod{72}$，
故 $R\ge73$。以上结论对任意行号成立。对任意二次幂 $T_0\mid j$ 和奇因子 $u\mid n$，得到

$$
9\mid n-1\ \Longrightarrow\ 16T_0^6u^3<3n,\qquad
3\mid n,\ 3\nmid j\ \Longrightarrow\ 272T_0^6u^3<81n.
$$

## 两种商的乘积模九相同

回到移位商记号 $V=Dw$、$Y=Dz$。为避免与上一节的列号商混淆，本节只用 $w,z$ 表示这两个移位商。
由 $D\le Y<5B$ 和 $B^2<n$ 得 $(8D)^3<100000n^2$，从而 $8D<2^h$，其中 $2^h$ 是行号的二次幂部分。
因此 $16D\mid n$，行恒等式给出

$$
wB+z\equiv wB^3+z\equiv0\pmod8.
$$

当 $L=3$ 时，两个构造中的 $K,V$ 分别相等。由 $Y=K+3B$、$AK=3+VB^2$ 和 $W+(3B-K)V=9A$ 得

$$
VY^2+27=KW+9BKV.
$$

此时 $3\nmid K$，故 $3\nmid AVY$。上一节的模九限制给出 $(n,VY^2)\bmod9$ 只能为
$(4,4)$ 或 $(7,5)$。因 $3\nmid D$，有 $D^3\equiv\pm1\pmod9$，所以 $wz^2\equiv\pm4\pmod9$。
结合模八式与非立方条件，得到下表中的下界。

| $B\bmod8$ | $1$ | $3$ | $5$ | $7$ |
|---|---:|---:|---:|---:|
| $L=1$ 时的 $wz^2$ | $7$ | $5$ | $3$ | $9$ |
| $L=3$ 时的 $wz^2$ | $23$ | $5$ | $59$ | $41$ |

例如在 $L=3$ 时，若 $z>1$，则 $3\nmid z$ 给出 $z\ge5$。若此时 $wz^2<59$，则 $w=1$、$z=5$ 或 $7$。
若 $z=1$，直接联立 $w\equiv-B\pmod8$ 和 $w\equiv\pm4\pmod9$ 即可。
对于 $L=1$、$B\equiv7\pmod8$ 的一格，还用到了非立方定理排除 $w=z=1$。

由 $16D^3wz^2<9L^3n$ 推出若 $9\mid n-1$，则 $16D^3<3n$。
若 $n$ 为平方，雅可比符号限制 $B\equiv1,7\pmod8$，于是 $368D^3<243n$。
若再有 $9\mid n-1$ 或 $3\nmid n-1$，则 $112D^3<9n$。
[完整证明](../Erdos699/CubicShiftedResidue.lean) 还给出了以 $n+3D$ 模九的余数为条件的界。
