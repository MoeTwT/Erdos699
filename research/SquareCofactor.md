# 平方行中平方根两侧的同余分组界

设 $3<j\le n/2$ 且 $\binom n3$ 与 $\binom nj$ 没有共同奇素因子。若
$n=X^2$，$DQ=X-1$ 或 $DQ=X+1$，并且 $Q\mid j$ 或 $Q\mid n-j$，则

$$
 X<2^{19}D^{12}.
$$

此即 `SquareCofactor.lean` 中的 `Erdos699I3.i3_square_group`。
$Q$ 可由多个素数幂组成，且无须 $\gcd(D,Q)=1$。
若只考虑 $X-1$ 的单个素数幂，已有的高位估计
`Erdos699I3.i3_square_cofactor` 给出较强的 $X<2^8D^4$。
[Foundation-0 的分组估计](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/cubic/README.md)
处理的是 $n=2X^2$。这里用第二个整数商处理 $n=X^2$，没有查到该情形的同一估计。

## 第一个整数商

令 $e=\pm1$，$H=X+e=DQ$，$V=X-e$，$N=n-2=HV-1$。由
$2^{18}\mid n$，可设 $X$ 偶且 $V\ge20$。$H,V$ 互素，$D,Q,V$ 均为奇数。
取 $x=j$ 或 $x=n-j$，使得 $x=Qk$，则 $0<k<DV$。既有整除条件给出

$$
 V\mid 3x(x-1),\quad V\mid x(x-1)(x+1),\quad N\mid x(x-1)(x-2).
$$

其中第二条利用 $n-1\mid j(j-1)(j-2)$ 及 $n-1\mid3j(j-1)$。
反射方向可直接取 $n-j\equiv1-j\pmod{n-1}$ 及 $n-j\equiv2-j\pmod{n-2}$。

令 $z=2k-eD$。由 $DQ=V+2e$ 得
$V\mid3kz$ 和 $V\mid k(4k^2-D^2)$。
模 $N$ 有 $DVx\equiv k$，故

$$
 A=\frac{4k(DV-k)(2DV-k)}N\in\mathbb Z_{>0},\qquad
 d=\frac{A+D^2k}{V}\in\mathbb Z_{>0}.
$$

第二个整除式用到 $A\equiv-4k^3\pmod V$。
由 $8k(DV-k)\le 2D^2V^2<3D^2N$ 得 $A+D^2k<3D^3V$。

## 第二个整数商

记 $L=(3d-2D^3)V-eD^3-2A=D^2z+(d-2D^3)V$。将
$A=dV-D^2k$ 代入 $AN=4k(DV-k)(2DV-k)$，展开得

$$
 2L+z^2(z-6DV+3eD)+zV(9D^2V-10eD^2)
      +V^2(9eD^3-2dV-4ed)=0.
$$

因 $V\mid3kz$，将上式乘 $9(DV-k)(2DV-k)$ 后，后三项均为 $V^2$ 的倍数。
再乘 $4k$，利用 $\gcd(2N,V)=1$，得到

$$
 T=\frac{9AL}{V^2}\in\mathbb Z.
$$

置 $C=3d^2-6D^3d+D^6$。把 $D^2k=dV-A$ 代入第一式，第二式消去 $A^2$，
约去 $V^2$，得到

$$
 (2T-9C)A-eD^3T+V\bigl(-3Td+4TD^3+36d(d-D^3)(d-2D^3)\bigr)=0.
$$

于是模 $V$ 有 $(2T-9C)A\equiv eD^3T$ 和
$(2T-9C)L\equiv-eD^3(4T-9C)$。两者相乘，利用 $V^2\mid9AL$，得
$V\mid9T(4T-9C)$。若 $T=0$，则 $L=0$，第二个同余直接给 $V\mid9C$。
又 $C=3(d-D^3)^2-2D^6$，$D$ 奇，所以 $4\nmid9C$，特别地 $4T-9C\ne0$。

## 大小界

$0<d<3D^3$，$0<A<3D^3V$，且
$L=dV+2D^2k-2D^3V-eD^3$，故 $|L|\le4D^3V$。
于是 $|T|\le108D^6$，$|C|\le10D^6$。
当 $T\ne0$ 时，

$$
 V\le 9|T|\,|4T-9C|\le 9\cdot108\cdot522 D^{12}=507384D^{12}.
$$

$T=0$ 时有 $V\le 9|C|\le90D^6$。最后用 $X\le V+1$ 即得所述结论。
若两侧都分成多个余数组且余因子够大，此估计没有排除这样的行。
