# 三阶反例的二元三次式与判别式下降

**证明状态**　[三次式](../Erdos699/CubicHessian.lean)、[平方因子下降](../Erdos699/CubicHessianDescent.lean) 和 [素数高次幂下降](../Erdos699/CubicHessianPrimes.lean) 的主要结论均已在 Lean 中验证。证明不依赖椭圆曲线导子表。以下给出反例的必要条件，仍未排除全部三阶反例。

## 1. 结论

设 $3<j\le n/2$ 且 $\binom n3$ 与 $\binom nj$ 没有共同奇素因子。记

$$
 G=\gcd(n,j),\quad N=n/G,\quad J=j/G,\quad
 N=d2^a,\qquad d\in\{1,3\},\quad a\ge36.
$$

令 $H=dG$，$X=3J(N-J)/(n-1)$。下文构造一个正整数

$$
 e=\frac{4X^2(G^2X-3)}{d^4(n-2)^2}.
$$

有 $n=H2^a$，$16eH^4<27n$，$e\bmod 8\in\{0,1,5\}$。若 $G$ 为奇数，则 $8\mid e$。

任取分解 $e=kw^2$，其中 $w$ 为奇数。对每个同时整除 $w$ 和 $3X/d^2$ 的素数 $p$，要求 $p\mid k$，当 $p=3$ 时进一步要求 $81\mid k$。则

$$
 \begin{aligned}
 & k\ge229,\qquad 8\mid k\Longrightarrow k\ge568,\qquad
 k\equiv1\pmod8\Longrightarrow k\ge961,\\
 & k_{\mathrm{odd}}\ge71,\qquad
 9088\,w^2 u^4<27n\quad(u\mid n,\ u\text{ 为奇数}).
 \end{aligned}
$$

这里 $k_{\mathrm{odd}}$ 是 $k$ 的奇部。Lean 入口为 `Erdos699I3.i3_hessian_prime_bounds`，其中 $3X/d^2$ 写作二元三次式的末项 Hessian 系数 `f.C`，其等式由第 2 节的系数直接展开得到。

特别地，即使不计算 $X$，也可以把 $e$ 中每个 $p\ge5$ 的正指数降至同奇偶性的 $1$ 或 $2$，将 $3$ 的指数在至少为 $6$ 时降至 $4$ 或 $5$。以上不等式对同时降幂所得的 $k$ 仍成立。例如，$e$ 的奇部不可能是 $5$ 或 $7$ 的任意次幂，因为降幂后的奇部至多是 $49$。

## 2. 二元三次式

写 $q=2X(N-2J)/(n-2)$。由 [CubicCover.lean](../Erdos699/CubicCover.lean) 的整数坐标与 [CubicThreeQ.lean](../Erdos699/CubicThreeQ.lean) 的 $3\mid q$，得到整系数三次式

$$
 F(U,V)=\frac{3(JU-NV)^3-3X(JU-NV)U^2+qU^3}{3dN^2}.
$$

系数按 $U^3,U^2V,UV^2,V^3$ 的顺序为

$$
 (\alpha,\beta,\gamma,\delta)=
 \left(\frac{J(j-1)(j-2)}{d(n-1)(n-2)},\,
 \frac{GX-3J}{d},\,\frac{3J}{d},\,-2^a\right).
$$

直接展开得 $\operatorname{disc}F=e$，$\gamma$ 为奇数且 $8\mid\delta$。$F$ 在所有非零整数向量上取非零值。关于原三次式的背景，可参见公开研究笔记中的[不可约性证明](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_irreducibility)与[导子讨论](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_conductor)。这里的 $e$ 等于其中的 $D_0$。

设

$$
 A=\beta^2-3\alpha\gamma,\qquad B=\beta\gamma-9\alpha\delta,\qquad
 Z=\gamma^2-3\beta\delta=3X/d^2,\qquad
 P=2\beta^3-9\alpha\beta\gamma+27\alpha^2\delta .
$$

其恒等式为 $4AZ-B^2=3e$ 与 $4A^3=P^2+27e\alpha^2$。正定 Hessian 二次型 $AU^2+BUV+ZV^2$ 的最小正值 $m$ 满足 $m^2\le e$。取达到最小值的本原向量作整基第一列，令 $b$ 与 $r$ 为换基后三次式首项及 $P$ 的绝对值。由不可约性，

$$
 b,r>0,\qquad 4m^3=r^2+27eb^2,\qquad
 z^3-3mz\pm r\ne0\quad(z\in\mathbb Z).
$$

若 $3\mid m$，则 $27\mid r$。若 $e\equiv1\pmod8$，从 $\gamma$ 奇且 $8\mid\delta$ 得 $F(U,V)\equiv UV(U+V)\pmod2$，故 $2\mid b$。

由 $27b^2<4m$，当 $e<568$ 时 $m\le23$ 且 $b=1$。Lean 内核核验必要条件的有限表，只留下 $148,229,316,404,469,564$。限制 $e\bmod8\in\{0,1,5\}$ 后，最小可能值为 $229$，且其中没有 $8$ 的倍数。若 $e\equiv1\pmod8$ 且 $e<961$，则 $b=2$，$m\in\{28,29,30\}$，再由 $m^3-27e$ 必为正平方数排除。有限表仅用于小判别式，行号 $n$ 从未受到搜索上界的限制。

## 3. 与末项 Hessian 系数互素时的下降

现设某个这样的三次式满足 $\operatorname{disc}F=kw^2$，$w>0$，$\gcd(w,Z)=1$，$k\equiv0,1\pmod4$。这里允许 $w$ 为偶数。平移 $V\mapsto V+tU$ 使 $B'=B+2Zt=ws$ 且 $s\equiv k\pmod2$。确实，$B\equiv wk\pmod2$，只需解 $Zt\equiv(wk-B)/2\pmod w$。

此时 $4A'Z=w^2(s^2+3k)$，括号内为 $4$ 的倍数，故 $w^2\mid A'$。使用恒等式

$$
 Z\beta'=\gamma' B'-3\delta A',\qquad
 3\alpha'\gamma'=\beta'^2-A'
$$

得到 $w\mid\beta'$，$\gcd(w,\gamma')=1$ 和 $w^2\mid3\alpha'$。再展开判别式，得 $w^2\mid4\alpha'$，从而 $w^2\mid\alpha'$。换成系数

$$
 (\alpha'/w^2,\ \beta'/w,\ \gamma',\ w\delta)
$$

即得判别式为 $k$ 的整系数三次式，仍没有非零有理零点，末两项的奇偶条件和 $Z$ 都保持不变。

特别地，$Z$ 总为奇数。写 $e=2^h v$，$v$ 为奇数。若 $h$ 为奇数，则 $h\ge3$，可降至 $8v$，故 $8v\ge568$。若 $h$ 为偶数且 $v\equiv1\pmod4$，可降至 $v\ge148$。其余情形可降至 $4v$，若 $v<71$，上节有限表只允许 $4v=148$，与 $v\equiv3\pmod4$ 矛盾。故总有 $v\ge71$。

## 4. 不要求互素的素数高次幂下降

设 $p$ 为奇素数。当 $p\ge5$ 时假设 $p^3\mid\operatorname{disc}F$，当 $p=3$ 时假设 $3^6\mid\operatorname{disc}F$。若 $p\nmid Z$，直接使用第 3 节。若 $p\mid Z$ 且 $p\nmid\delta$，分两种情况。

- $p\ge5$ 时平移使 $p\mid\gamma'$。由 $p\mid Z$ 得 $p\mid\beta'$，由 $p\mid B'$ 得 $p\mid\alpha'$。判别式中除 $-27\alpha'^2\delta^2$ 外的各项均被 $p^3$ 整除，故 $p^2\mid\alpha'$。
- $p=3$ 时先由 $3\mid Z$ 和判别式得 $3\mid\gamma,\beta$，再平移使 $3\mid\alpha'$。写 $(\alpha',\beta',\gamma')=3(A_1,B_1,C_1)$。将判别式除以 $27$ 后模 $3$ 计算可知 $3\mid B_1$。代回后除以 $3$ 再比较得 $3\mid A_1 C_1^3$。若 $3\mid C_1$，则原判别式中除 $-27\alpha'^2\delta^2$ 外的各项均被 $3^6$ 整除，仍得 $3\mid A_1$。因此 $9\mid\alpha'$。

两种情况均可按第 3 节的方法去掉一个 $p^2$。若 $p\mid Z,\delta$，则 $p\mid\gamma$。尝试 $U\mapsto U\pm8V$，两次都无法使末项系数变为单位时，由末项的和与差可知 $p\mid\alpha,\beta$。此时四个系数都可除以 $p$，判别式去掉 $p^4$。

最后对 $w$ 作强归纳，先处理 $w$ 中不整除 $Z$ 的素数。其余素数满足第 1 节的保留条件，逐次使用本节的下降。遇到去掉 $p^4$ 的情况，若 $p^2\mid w$ 就将 $w$ 替换为 $w/p^2$。否则 $p^2\mid k$，将 $w,k$ 分别替换为 $w/p,k/p^2$，再用下界在乘回奇平方时保持成立。此处只对数值下界作归纳，毋须声称任意指定的 $k$ 都已经是某个三次式的判别式。

因 $w$ 为奇数，$k\equiv e\pmod8$。对任意奇数 $u\mid n$，有 $u\mid H$。若 $H$ 为奇数，则 $k\ge568$。若 $H$ 为偶数，则 $2u\mid H$ 且 $k\ge229$。两种情况都给出 $568u^4\le kH^4$，乘以 $16w^2$ 即得第 1 节的估计。

这些条件允许 $k$ 随 $n$ 增大而无界，尚不足以证明反例有限或不存在。
