# 保留末项系数的三次式下降

设 $3<j$、$2j\le n$，且 $\binom n3$ 与 $\binom nj$ 没有公共奇素因子。以下结论均在这个反例假设下推出。它们还没有排尽所有可能的 $n,j$。

写 $G=\gcd(n,j)$，$n=Gd2^a$，$d\in\{1,3\}$。沿用[二元三次式归约](CubicHessian.md)中的 $f=(\alpha,\beta,\gamma,\delta)$。记 $e=\operatorname{disc}(f)$、$Z=\gamma^2-3\beta\delta$，则
$\delta=-2^a$、$a\ge36$、$d^2Z=3X$。由[综合归约](../Erdos699/CubicHessianFloor.lean)，以下界和素因子条件同时作用于这一个判别式。

## 只由 2 和 3 构成的判别式全部排除

先假设 $e=2^h3^s$。[原来的指数限制](CubicHessianFurther.md)给出 $h\ge3$ 为奇数，$s\ge5$ 且 $s\equiv1,5\pmod6$。令 $k=(h-3)/2$。

1. 由于 $Z$ 是奇数，可以从判别式中消去 $2^{2k}$，末项系数乘以 $2^k$。
2. 只要 $s\ge8$，就可以把 $s$ 减六，同时保持末项系数。归纳后 $s$ 只可能为 5 或 7。后一种情形再下降一次，消去 $3^2$，末项系数乘以 3。
3. 现在判别式恰为 $2^3 3^5=1944$。在最短 Hessian 方向上，范数恒等式唯一确定参数 $K=27$、$|\alpha'|=1$。把原来的方向变换到[统一代表](../Erdos699/CubicU1944Rep.lean)上，得到

$$
x^3-9xy^2+6y^3=-m2^{a+k},\qquad x-y\text{ 为奇数},\qquad m\in\{1,3\}.
$$

[指数下降](../Erdos699/CubicNoSmooth.lean)保留了变换后指数和 $m$ 的具体值。[两个指数方程的排除定理](../Erdos699/CubicU1944Exclude.lean)只需 $a+k\ge8$。这个统一阈值不能再降，因 $(x,y)=(6,5)$ 给出 $-3\cdot2^7$。

证明这个排除定理时，取 $\theta^3=9\theta-6$，在基底 $1,\theta,\theta^2$ 下计算。$-x+y\theta$ 的范数为 $m2^{a+k}$。奇偶条件排除了模二的重根，所以可以[逐次除去](../Erdos699/CubicU1944Pi.lean)范数为二的 $\pi=2-2\theta-\theta^2$，若 $m=3$ 再除去范数为三的 $\sigma=-9+\theta+\theta^2$。

对剩下的范数一元素 $q=x_0+y_0\theta+z_0\theta^2$，使用正定高度

$$
H(q)=\operatorname{Tr}(q^2)=3(x_0+6z_0)^2+18(y_0-z_0)^2+36z_0^2.
$$

令 $U=1-3\theta+\theta^2$、$V=1-2\theta^2$。若分别乘以 $U,V^{-1},U^{-1}V$ 都不降低高度，三个高度差的非负多项式恒等式就给出 $H(q)\le2673$。[严格下降证明](../Erdos699/CubicU1944Descent.lean)在这个有证明的有限区域内再允许乘以 $U^{-1}$，只剩恒等元无法降低。由高度归纳及有限模像中的逆元，[任意模数下](../Erdos699/CubicU1944Factor.lean)都可用 $U^bV^c$ 表示剩余单位的同余类，其中 $b,c$ 为非负整数。

于是 $\pi^{a+k}U^bV^c$ 或 $\sigma\pi^{a+k}U^bV^c$ 的第三个坐标必须为零。对这三个无界指数，[周期证明](../Erdos699/CubicU1944Sieve.lean)先核验每个模数的三个周期，再证明每次提升保留所有可能解。[第一支](../Erdos699/CubicU1944One.lean)在模 31 的步骤结束。[第二支](../Erdos699/CubicU1944Three.lean)在模 127 后剩 36 类，模 23041 时每类有 64 种提升，全部排空。这里的有限计算只处理已证明覆盖全体解的余类。

## 把原判别式的下界提高到 1509

在同一代表的同一方向上，同时使用 $F(x,y)=-2^a$ 和 $Z=H_f(x,y)$，并保留

$$
Z\equiv1\pmod8,\quad Z(Z^2+3e)\equiv q^2\pmod{64},\quad
4Z^3-27eF(x,y)^2+12eZ=p^2.
$$

下表列出三个新排除值。各行链接给出代表变换、单位下降和对任意指数成立的余类证明。

| $e$ | $F(x,y)$ | $Z$ | 证明 |
|---|---|---|---|
| 1016 | $x^3+x^2y-6xy^2-2y^3$ | $19x^2+12xy+42y^2$ | [代表](../Erdos699/CubicU1016Rep.lean)、[下降](../Erdos699/CubicU1016Descent.lean)、[筛法](../Erdos699/CubicU1016Sieve.lean)、[结论](../Erdos699/CubicU1016Exclude.lean) |
| 1304 | $x^3-8x^2y-9xy^2-2y^3$ | $91x^2+90xy+33y^2$ | [代表](../Erdos699/CubicU1304Rep.lean)、[下降](../Erdos699/CubicU1304Descent.lean)、[筛法](../Erdos699/CubicU1304Sieve.lean)、[结论](../Erdos699/CubicU1304Exclude.lean) |
| 1384 | $x^3-5x^2y-2xy^2+2y^3$ | $31x^2-8xy+34y^2$ | [代表](../Erdos699/CubicU1384Rep.lean)、[下降](../Erdos699/CubicU1384Descent.lean)、[筛法](../Erdos699/CubicU1384Sieve.lean)、[结论](../Erdos699/CubicU1384Exclude.lean) |

对 1304，两个最短方向上的首项系数绝对值都为二，因此要额外证明整变换能得到首一代表。模 79 后还有八类，模 70201 的 216 种提升全被排除。对 1384，改用 $\pi V^{60}$、$UV^{25}$、$V$，第三个指数吸收前两个指数引入的偏移。这样可以缩短模 7 和模 13 的部分周期，模 71 后没有剩余类。

[区间分类](../Erdos699/CubicFloor1264.lean)证明，在已知 $e\ge1016$ 且排除等号后，若 $e<1509$ 则必为 1304 或 1384。这结合上表给出 $e\ge1509$。由 $16e(Gd)^4<27n$ 得

$$
24144(Gd)^4<27n,\qquad 24144n^3<27(2^a)^4.
$$

[公共因子定理](../Erdos699/CubicCommonPower.lean)还证明同一个 $2^a$ 整除 $n$ 和两个二项式。

## 保留六次幂和同一个方向

当 $e=2^h3^r u^6$ 且 $\gcd(u,6)=1$ 时，[六次幂下降](../Erdos699/CubicMarkedDescent.lean)把 $u$ 分成两个因子。取 $s=\gcd(u,X)$、$v=u/s$，可证 $s^3\mid X$、$v>1$、$\gcd(v,X)=1$，并且

$$
z^3-9z+6\equiv0\pmod{2^a v^3}
$$

有整数解。特别地，$u$ 至少有一个大于三的素因子不整除 $X$，且三次多项式模该素数有根。另有 $d=1$、$9\mid X$，当 $r\equiv1\pmod6$ 时 $a+(h-3)/2\equiv1\pmod3$。见[模根](../Erdos699/CubicSixthRoot.lean)、[三进整除](../Erdos699/CubicSixthContent.lean)和[指数同余](../Erdos699/CubicSixthResidue.lean)。

对一般判别式，[方向恒等式](../Erdos699/CubicMarkedDirections.lean)要求所有模数在同一个约化方向上同时通过。比如 $5589$ 对 $11,83$ 以及 $62501$ 对 $5,17$，每个模数单独测试都有候选，联合测试则没有。这些测试需要[对应的整除和素因子条件](../Erdos699/CubicMarkedFamilies.lean)，不能直接据此排除两个裸判别式。

同一文件排除了全部 $E\cdot4^k p^r u^6$，其中 $k\ge0$、$r\ge1$、$\gcd(u,6)=1$，$(E,p)$ 属于

$$
(229,5),(229,17),(316,5),(469,5),(568,23),(592,11),
(621,5),(733,17),(837,29),(961,5),(1944,5).
$$

最后，令 $B=\gcd((n-2)/2,j-1)$，$n-2=2AB$、$X=Ar_0$。可同时得到
$\gcd(d^4e,X^2)=r_0^2\gcd(3,A)$。若 $e$ 为平方，则存在 $m=x^2+27y^2\ge31$ 同时整除 $\sqrt e$ 和 $3r_0$，其中 $x,y>0$。这给出 $r_0\ge21$，若 $d=3$ 则 $r_0\ge93$。见[精确公因数](../Erdos699/CubicMiddleGCD.lean)、[平方类的限制](../Erdos699/CubicSquareMiddle.lean)及[两列的素因子条件](../Erdos699/CubicInertColumns.lean)。
