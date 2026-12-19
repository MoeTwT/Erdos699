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

## 5. 三整除性与更小的候选集合

[三整除引理](../Erdos699/CubicThreeQ.lean) 给出 $3\mid q$，故 $3\mid Y$。先设 $3\nmid X$。第三节中的 $V$ 是 3 的倍数，所以 $3\mid L$，进而 $3\mid L/X^3$。约去这个因子后得到

$$
 k^2\le4e,\qquad k^3=p^2+27ed^2,\qquad p,d>0.
$$

若 $3\mid X$，由 $4X^3=CN^2+3q^2$ 与 $3q^2g^2+4CNg=4C+12X^2$，分别在 $3\nmid N$ 和 $3\mid N$ 时得到 $27\mid C$。

另有一种可强化的情形。若 $3\mid N$，则 $X=3x$，且 $3\nmid x$。因为 $\gcd(N,J)=1$，故 $3\nmid J(N-J)$，可用 $3J(N-J)=(n-1)X$ 排除 $9\mid X$。设 $C=81ew^2$，$\gcd(X,w)=1$，对参数 $81e$ 使用第一至三节。此时 $3\mid z$，从构造知 $3\mid v$。由 $81eu^2+3v^2=kX$ 知 $9\mid k$。又 $3\mid D,Y$，所以 $243\mid L$，从而 $9\mid L/X^3$。原小范数等式于是给出 $27\mid P/X^3$。把 $k,P/X^3,L/X^3$ 分别除以 $9,27,9$，再次得到本节开头的等式与上界。模 4、模 8 的限制也都保留。

[加强的检验](../Erdos699/CubicStrongBound.lean) 用 $27d^2\le4k$ 缩短搜索。在 $1\le e<77$ 内只剩 $24,52,68$。对 $C$ 使用 $C+3\equiv3g^2\pmod8$，再考虑 $w=1,2,4$，得到 $C\ge77$，奇数 $g$ 时有 $C\ge216$。其中 $27\mid C$ 的分支只需用同余条件。若奇数 $u\mid n$ 却不整除 $g$，则 $u\mid3g$、$3\mid N$、$81\mid C$，可对 $C/81$ 使用同样的下界。结合偶数 $g$ 时 $2u\mid g$ 或 $2u\mid3g$，两种情形均有 $216u^4\le Cg^4$。由 $16Cg^4<27n$ 得 $128u^4<n$。

## 6. 约去 27 后的互补范数

设 $C=27ew^2$ 且 $\gcd(X,w)=1$。由 $X^3=CD^2+3Y^2$ 及 $3\mid Y$，可写 $X=3x$、$Y=3y$。记 $A=wD$，于是

$$
 x^3=eA^2+y^2,\qquad \gcd(x,A)=1.
$$

互素性来自 $N=2D$ 的奇部整除 3、$x$ 为奇数，以及第五节中 $3\mid N$ 时 $3\nmid x$。这次选 $s$ 使 $As\equiv y\pmod x$，在 $v\equiv su\pmod x$ 的格里取最小的非零值 $eu^2+v^2=kx$。对第二节的引理使用参数 $3e$，所得上界为 $(3k)^2\le12e$。

现在令 $U=u(eu^2-3v^2)$、$V=v(3eu^2-v^2)$ 及 $xr=yu-Av$。有

$$
 A^2(yU-AV)=-x^3(r^3-3xru^2+2yu^3).
$$

因而 $x^3\mid yU-AV$。右边括号内为原不可约三次式的三分之一。在 $u\ne0$ 时它不能为零，$u=0$ 时直接代入也可看出 $yU-AV\ne0$。换用 $(-v,eu)$ 又得到 $eAU+yV\ne0$。最后

$$
 (eAU+yV)^2+e(yU-AV)^2=x^6 k^3.
$$

两项同时除以 $x^6$ 后，正整数解满足 $k^3=p^2+eb^2$，$3k^2\le4e$。这排除了 $e=1,2$，进而排除全部 $C=27\cdot 2^a$。证明见 [CubicTwist](../Erdos699/CubicTwist.lean)。

当 $g$ 为奇数时 $8\mid C$。若 $27\mid C$ 且 $0<C<392$，唯一候选 $216$ 已被排除。否则在第五节的检验中取 $w=2,4,8$。小于 98 的参数只有 $24,52,68,77,79,80$ 可以通过，代入三个缩放依次排除 $C<392$。在 $u\nmid g$ 的分支，对 $C/81$ 可以直接使用加强的检验。偶数 $g$ 时沿用 $C\ge77$ 和 $2u\mid g$ 或 $2u\mid3g$。综上得到 $392u^4\le Cg^4$，于是 $6272u^4<27n$。
