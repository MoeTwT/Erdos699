# 三阶三次式的六次幂与惰性素数

**证明状态**　本文各下降命题均已在 Lean 中验证。它们与[原三次式和平方因子下降](CubicHessian.md)使用同一判别式 $e$，无需导子表或任何外部计算。仍未得到对所有判别式的矛盾。

沿用 $F=(\alpha,\beta,\gamma,\delta)$，$Z=\gamma^2-3\beta\delta$。以下称整系数三次式满足基本条件，是指它在所有非零整数向量处非零，$\gamma$ 为奇数且 $8\mid\delta$。原始三次式还满足 $\delta=-2^a$。

## 1. 只含二和三的判别式

若 $e=2^h3^s$，则

$$
 h\ge3,\quad h\equiv1\pmod2,\qquad
 s\ge5,\quad s\equiv1,5\pmod6.
$$

因而必有 $e=1944w^2$。进一步保留末项系数后，[两个指数方程的证明](CubicMarked.md)已经排除了这里的全部情形。见 [CubicHessianSmooth.lean](../Erdos699/CubicHessianSmooth.lean) 的 `i3_hessian_smooth`。

首先，若 $3\nmid Z$，由平方因子下降可以把 $3$ 的指数降至零或一，与判别式奇部至少 $71$ 矛盾。故 $3\mid Z$。

当 $s\ge8$ 时，末系数为模 $3$ 的单位。按原来的三进下降平移后，已有 $9\mid\alpha,\beta$ 和 $3\mid\gamma$。写 $\alpha=9A,\beta=9B,\gamma=3C$，则

$$
 3^3\mid 3B^2C^2-4AC^3-12B^3\delta-9A^2\delta^2+18ABC\delta.
$$

若 $3\nmid A$，依次模 $3,9,27$ 得 $3\mid C$、$3\mid B$、$3\mid A$，矛盾。于是可换成
$(\alpha/27,\beta/9,\gamma/3,\delta)$，判别式正好除以 $3^6$，基本条件与末项单位条件都保留。

递归至 $s\le7$。当 $s=6,7$ 时，普通三进下降消去 $3^2$ 或 $3^4$，后者使奇部小于 $71$。对 $s\le5$，奇部下界只允许 $4,5$。若 $s=4$，在二进位去掉平方后只剩 $81$ 或 $648$，均不可行。若 $s=5$ 且 $h$ 为偶数，则 $h=0$ 与判别式模 $4$ 的条件冲突，余下情形降至 $972$。对 $648,972$，约化 Hessian 最小值 $m<32$，首系数绝对值 $b\le2$，二者都没有 $4m^3-27eb^2$ 为正平方数的候选。这个有限判断由 Lean 内核完成。

## 2. 同时去掉任意多个大素数的六次幂

任取 $e=kw^6$ 且 $\gcd(w,6)=1$。则存在满足基本条件且末系数不被 $3$ 整除的整系数三次式，其判别式为 $k$。因此 $k$ 的奇部至少为 $71$，而且第 1 节的限制对

$$
 e=2^h3^s w^6,\qquad \gcd(w,6)=1
$$

同样成立。见 [CubicHessianPowers.lean](../Erdos699/CubicHessianPowers.lean) 的 `Hessian.Binary.sixth` 和 `i3_hessian_sixth`。

对 $p\mid w$，若 $p\nmid Z$，用原来的平方下降去掉 $(p^3)^2$。否则由归纳条件 $p\nmid\delta$，令 $V\mapsto V+tU$ 使 $p^2\mid\gamma$。由 $p\mid Z$ 及 Hessian 行列式知 $p\mid\beta,\alpha$。将判别式除以 $p^2$ 后模 $p$ 计算，得 $p^2\mid\alpha$。再依次除以 $p^3,p^4$ 比较，得到 $p^2\mid\beta$ 和 $p^3\mid\alpha$。换成 $(\alpha/p^3,\beta/p^2,\gamma/p,\delta)$ 即可。

归纳条件是对所有尚要处理的素数 $q$，至少有 $q\nmid Z$ 或 $q\nmid\delta$。第一种下降保持 $Z$ 不变且仅将 $\delta$ 乘以 $p^3$，第二种下降保持 $\delta$ 不变且将 $Z$ 除以 $p^2$，故这一条件始终保持。

## 3. 惰性素数的任意偶次幂

任取 $e=kw^2$，$w$ 为奇数。假设每个 $p\mid w$ 都大于 $3$ 且满足

$$
 x^2+3ky^2\equiv0\pmod p\quad\Longrightarrow\quad y\equiv0\pmod p.
$$

这等价于 $-3k$ 模 $p$ 不是平方剩余。则存在满足基本条件的整系数三次式，其判别式恰为 $k$，所以原来的约化 Hessian、奇部及分裂情形下界全部适用。见 [CubicHessianInert.lean](../Erdos699/CubicHessianInert.lean) 的 `i3_hessian_inert`。

对 $p\mid w$，若 $p^2\mid w$，原来的素数高次幂下降去掉 $p^2$ 或 $p^4$ 都能继续归纳。设 $w=pt$ 且 $p\nmid t$。如 $p\mid Z$，由末项恒等式

$$
 4Z^3=(2\gamma^3-9\delta\gamma\beta+27\delta^2\alpha)^2
       +27k(pt)^2\delta^2
$$

知括号内为 $p$ 的倍数。两边除以 $p^2$ 后模 $p$ 计算，上述惰性条件推出 $p\mid3t\delta$，故 $p\mid\delta$，进而 $p\mid\gamma$。

若原式或任一换元 $U\mapsto U\pm8V$ 后的 $Z$ 是模 $p$ 的单位，就能直接去掉 $p^2$。否则三式的末系数均被 $p$ 整除，由和与差可知 $p\mid\alpha,\beta$。此时四个系数都被 $p$ 整除，故 $p^4\mid\operatorname{disc}F$。这与 $p\nmid kt$ 矛盾。

三条结论只涉及必要条件，未将下降后满足这些条件的三次式视作反例。

## 4. 平方判别式的分裂素数

若 $e=z^2$，则必有素数 $p\mid z$ 且 $p\equiv1\pmod3$。否则，对每个 $p>3$ 且 $p\mid z$，模 $p$ 不存在非平凡三次单位根，从而 $-3$ 不是平方。用第 3 节的下降消去所有这些素数的平方后，只剩 $2$ 和 $3$ 的偶次幂，与第 1 节矛盾。完整证明见 [CubicHessianSplit](../Erdos699/CubicHessianSplit.lean)。
