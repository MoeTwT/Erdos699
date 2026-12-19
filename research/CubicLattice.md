# 三阶反例必须给出一个更小的整数解

记 $g=\gcd(n,j)$，$N=n/g$，$J=j/g$。[整数约化](../Erdos699/CubicCover.lean) 给出 $X,C,q$。这里写 $D=N/2$，$Y=q/2$。因为 $N$ 偶且 $4X^3=CN^2+3q^2$，所以 $Y$ 也是整数。取任意 $C=ew^2$，要求 $\gcd(X,w)=1$。特别地，可以取 $e=C$，也可以除去任意整除 $C$ 的 4 的幂 $4^b$，因为 $X$ 是奇数。

[辅助方程](../Erdos699/CubicDescent.lean) 的结论是存在**正整数** $k,p,d$ 满足

$$
 k^2\le4e,\qquad k^3=p^2+3ed^2.
$$

若 $e\equiv1\pmod4$ 则 $k\not\equiv2\pmod4$。若 $e\equiv5\pmod8$ 则 $k\not\equiv4\pmod8$。以下说明为什么 $p$ 和 $d$ 都不能为零，以及如何把界用于无限多行。

## 1. 构造格

原来的等式可写成

$$
 X^3=e(wD)^2+3Y^2,\quad
 3Y^2g^2+2CDg=C+3X^2,\quad
 Y=XJ+D(gY-X).
$$

令 $z=gY-X$。消去 $Y^2$ 得到 $C(gD-1)^2=X^2(g^2X-3)$。两边乘 $C$，可得 $X\mid C(gD-1)$。于是

$$
 C+3z^2=6X(X-gY)-2C(gD-1)\equiv0\pmod X.
$$

选整数 $s,l$ 满足 $ws=z+Xl$。由于 $X$ 与 $w$ 互素，$X\mid e+3s^2$。考虑格中所有向量 $(u,v)=(u,su+Xt)$，其二次型 $eu^2+3v^2$ 恒为 $X$ 的倍数。

## 2. 最短向量

选使 $H=eu^2+3v^2$ 最小的非零格向量。若 $u,t$ 有大于 1 的公因子，将二者同时除以它可使 $H$ 变小。因此 $\gcd(u,t)=1$。由贝祖等式，可选另一个格向量 $(a,b)$ 使 $ub-va=X$。沿最短向量减去一个整数倍，使

$$
 2\lvert eua+3vb\rvert\le H.
$$

行列式仍为 $X$，故 $ea^2+3b^2\ge H$。于是

$$
 H^2\le H(ea^2+3b^2)=(eua+3vb)^2+3eX^2\le H^2/4+3eX^2.
$$

写 $H=kX$，得到 $k^2\le4e$。又因为 $X$ 奇，$u,v$ 不能同时为偶数。将 $H=kX$ 分别模 4 和模 8 即得开头的余数限制。[CubicLattice](../Erdos699/CubicLattice.lean) 使用整数带余除法实现最接近的整数倍。

## 3. 三次恒等式与非零性

令 $A=wD$，并定义

$$
 U=u(eu^2-9v^2),\quad V=3eu^2v-3v^3,\quad
 L=YU-AV,\quad P=eAU+3YV.
$$

有 $Yu-Av=Xr$，其中 $r=Ju-D(lu+wt)$。记 $F(r,u)=3r^3-3Xru^2+2Yu^3$。直接展开得到

$$
 A^2L=-X^3F(r,u).
$$

[不可约三次式](../Erdos699/CubicForm.lean) 在 $u\ne0$ 时没有有理根。对任意非零整数对 $(u,v)$，恒等式 $A^2L=-F(Yu-Av,Xu)$ 因而给出 $L\ne0$，其中 $u=0$ 时直接代入。把向量换成 $(-3v,eu)$，$L$ 变成 $3eP$，故 $P\ne0$。

由于 $N=2D$，对 $F(2r,2u)$ 应用 [lattice](../Erdos699/CubicForm.lean) 得 $4D^2\mid8F(r,u)$。结合上式有 $X^3\mid2w^2L$。因 $\gcd(X,2w)=1$，故 $X^3\mid L$。最后，

$$
 P^2+3eL^2=(eA^2+3Y^2)(eU^2+3V^2)=X^6k^3.
$$

所以 $X^3\mid P$。取 $p=\lvert P\rvert/X^3$ 和 $d=\lvert L\rvert/X^3$ 即得结论。

## 4. 有限证书的适用范围

对每个给定的 $e$，由 $3ed^2<k^3\le4ek$ 得 $d\le k$。只需取 $1\le k\le\lfloor\sqrt{4e}\rfloor$ 和 $1\le d\le k$，检验 $k^3-3ed^2$ 是否为正平方数。[CubicFilter](../Erdos699/CubicFilter.lean) 在 Lean 中证明了检验的完备性。

在 $1\le e\le32$ 内，仅 $4,6,15,16,18,20,24,27,29$ 通过必要条件。对其余每一个 $e$，排除的是所有满足 $C=ew^2$ 与 $\gcd(X,w)=1$ 的行，$n$ 与 $w$ 均不设上限。取 $e=C$，再用 $C+3\equiv3g^2\pmod8$ 和二次幂排除，得到 $C\ge24$，偶数 $g$ 时 $C\ge29$。这些是反例的必要条件，不能排除全部参数。
