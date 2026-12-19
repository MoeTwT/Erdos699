# 三阶中间因子的七次幂界

设 $i=3$、$3<j\le n/2$ 且没有共同奇素因子。记 $c=n-j$，$M=(n-2)/2$，$g=\gcd(n,j)$，再令

$$
 B=\gcd(M,j-1),\qquad A=M/B.
$$

因为 $(j-1)+(c-1)=2M$，所以 $B$ 也是 $\gcd(M,c-1)$。它收集了 $M$ 中对应中间余数 1 的因子。以下先证明 $B\ge11$，第 5、6 节再加强为 $B\ge41$。另一个结论有两个前提。若 $B$ 为素数幂且

$$
 2Bjc=(n-1)(n-2), \tag{1}
$$

则 $B^7<n$。一般情形是否必然排除仍未知。

## 1. 初步约束

沿用 [三阶约化](../Erdos699/CubicCover.lean) 的 $X=3jc/((n-1)g^2)$。由 $M\mid jc(j-1)$ 得 $A\mid jc$。因为 $A$ 与 $g(n-1)$ 互素，可写 $X=Ar$。令 $R=g^2 r$，则

$$
 3jc=(n-1)RA,\qquad 3\mid(n-1)R.
$$

已有的中心估计 $n^5<2500(n-2j)^6$ 和 $n>10^{20}$ 给出 $(n-2j)^2>3n$，因而 $4jc<(n-1)(n-2)$，故 $2R<3B$。三阶范数给出 $X\equiv3\pmod8$。由 $BX=Mr$ 和 $M\equiv-1\pmod8$ 得

$$
 r+3B\equiv0\pmod8. \tag{2}
$$

$B$ 为奇数。若 $B<7$，只剩 $B=5,r=1,g=1$ 或 $2$，此时 $3\mid n-1$，所以 $n$ 是二的幂且指数为偶数。但 $5\mid n-2$ 与平方剩余矛盾。若 $B=9$，则 $r=5$ 或 $13$，$g=1$，与 $3\mid(n-1)R$ 矛盾。若 $B=7$，则 $r=3,g=1$，必有 (1)。以上步骤见 [CubicMiddleGroup](../Erdos699/CubicMiddleGroup.lean) 和 [CubicMiddleSeven](../Erdos699/CubicMiddleSeven.lean)。

## 2. 用最高素数幂排除两端

设 $B=p^a$ 且满足 (1)。由初步约束和 $4B^2<3n$ 知 $n>m=2B+2$。素数 $p$ 整除 $\binom n3$，所以 $p\nmid\binom nj$。当 $p=3$ 时，$B\ge7$ 保证 $9\mid n-2$。将 (1) 改写成

$$
 (n-1)(n-m)=2B(j-1)(c-1).
$$

于是 $B^3\mid n-m$。取 $P$ 为整除 $n-m$ 的最高 $p$ 次幂，则 $P\ge B^3>m$。由 Lucas 定理，$j\bmod P\le m$。这个余数还必须为 $1\pmod B$，所以只能是 $1,B+1,2B+1$。若取两端中的任一个，则 $P\mid j-1$ 或 $P\mid c-1$，从而 $pP\mid n-m$，与 $P$ 的选取矛盾。因此

$$
 j\equiv B+1\pmod{B^3},\qquad n\equiv 2B+2+2B^3\pmod{B^4}.
$$

这是 [CubicMiddleLift](../Erdos699/CubicMiddleLift.lean) 的一般提升引理。

## 3. 排除 7

$B=7$ 时得到 $n\equiv702\pmod{2401}$。因 $g=1$，$n$ 只能为 $2^h$ 或 $3\cdot 2^h$。后者与 $n\equiv2\pmod7$ 矛盾。由 $2^{1029}\equiv1\pmod{2401}$，在整周期内检查得 $h\equiv151\pmod{1029}$。

取素数 $p=271657$。因 $2^{3087}\equiv1\pmod p$，故 $n\bmod p$ 只能为 $97870,50917,122870$。另一方面，(1) 给出

$$
 (7(n-2j))^2=35n^2+42n-28.
$$

右端的三个余数为 $183341,25205,63027$，它们的 $135828$ 次幂都为 $-1\pmod p$，由费马小定理均非平方。周期、素性和幂余数均由 Lean 核查。该论证覆盖所有 $h$，不限制行号。

## 4. 素数幂中间因子的大小

仍假设 $B$ 为素数幂且满足 (1)。令 $D=n/2$，由第二节有 $B^3\mid D-j$，从而

$$
 (2-B)D^2-3D+1=-B(D-j)^2\equiv0\pmod{B^7}.
$$

设 $T=1+B+B^3-2B^4+6B^5-18B^6$。直接展开可知 $T$ 满足同一同余。两个值之差分解为 $(D-T)((2-B)(D+T)-3)$，第二个因子为 $1\pmod B$，故 $B^7\mid D-T$。

当 $B\ge36$ 时，$-B^7/2<T<0$，于是 $D\ge B^7+T>B^7/2$。更小的 $B$ 直接用 $n>10^{20}$。这就证明了 [i3_middle_seventh](../Erdos699/CubicMiddlePower.lean)。

## 5. 对任意行号排除所有小于 23 的中间因子

由 $B\mid j-1,c-1$ 和 $3jc=(n-1)RA$ 得

$$
 (n-1)(RA-3)=3(j-1)(c-1).
$$

因为 $B$ 与 $n-1$ 互素，所以 $RA\equiv3\pmod{B^2}$，进而有

$$
 Rn\equiv2R+6B\pmod{B^3}.
$$

另一方面，$n=gd2^k$，其中 $d=1$ 或 $3$。联立 $n\equiv2\pmod B$ 与 $Rn\equiv R\pmod3$，即可完整确定指数 $k$ 的候选剩余类。若 $11\le B<23$，由 $2g^2r<3B$ 和 (2) 可列出全部参数。对每组参数，逐步将模数从 $B$ 提升到 $B^3$，或直接检查完整周期。每个周期 $T$ 都有 $2^T\equiv1$ 的证明。最后使用恒等式

$$
 (3B(n-2j))^2=3B(3B-2R)n^2+18BRn-12BR.
$$

例如 $B=11,R=15,gd=1$ 时，$k\equiv1031\pmod{1210}$，右端模 89 等于 24，其 44 次幂模 89 等于 88，矛盾。其余剩余类也可在适当的素数下排除，有一支需要额外分析。

当 $B=15,R=3,gd=1$ 时，周期和非平方检验将最后一支限制为 $k\equiv5\pmod{22500}$，于是 $n\equiv32\pmod{3125}$。取整除 $n-32$ 的最高 5 次幂 $P$。由 Lucas 定理，$x=j\bmod P\le32$。由 $30x(32-x)\equiv31\cdot30\pmod{3125}$ 得 $x$ 只能为 1 或 31。于是 $P\mid(j-1)(c-1)$。代入 $(n-1)(n-32)=30(j-1)(c-1)$ 得 $5P\mid n-32$，矛盾。

通用引理在 [CubicLabelSieve](../Erdos699/CubicLabelSieve.lean)，完整的剩余类证书和结论在 [CubicLabelCover](../Erdos699/CubicLabelCover.lean)。这里限制的是 $B$，指数 $k$ 和行号 $n$ 均无上界。

## 6. 进一步覆盖至 41

余下的 $23,25,27,29,31,33,35,37,39$ 沿用第 5 节的筛法。其中两支需要第 2 节给出的额外一位。若 $B$ 为素数且 $R=3$，由 (1) 得到第 2 节的模 $B^4$ 同余。

* $B=23,R=3,gd=3$ 时，先得 $k\equiv4\pmod{5819}$，再得 $k\equiv87289\pmod{133837}$。考虑模 $4\cdot133837$ 的四个提升。素数 535349 排除第 0、1、3 个提升，素数 730021 排除第 2 个提升。
* $B=31,R=3,gd=1$ 时，先得 $k\equiv6\pmod{4805}$，再得 $k\equiv4811\pmod{148955}$，这与模 297911 的平方检验矛盾。

[额外数位](../Erdos699/CubicLabelExtra.lean) 和三组证书 [A](../Erdos699/CubicLabelCoverA.lean)、[B](../Erdos699/CubicLabelCoverB.lean)、[C](../Erdos699/CubicLabelCoverC.lean) 一起得到 [完整下界](../Erdos699/CubicLabelLarge.lean) $B\ge41$。独立程序 [verify_labels.py](../scripts/verify_labels.py) 重新枚举 $11\le B<41$ 的所有 204 个 $(B,R,gd)$，检查完整的联合周期。程序通过只说明本节和第 5 节的余数计算正确。必需的同余和覆盖任意指数的推理也已由 Lean 证明。

若 $n$ 为平方，则 $2$ 是模 $B$ 的平方，雅可比符号的补充律给出 $B\equiv1,7\pmod8$。结合 (2) 得 $r\equiv5,3\pmod8$。由此对所有行都有 $R\ge3$。否则 $g=r=1$，且 $3\mid n-1$。既然 $n=d2^k$，必有 $d=1$ 且 $k$ 为偶数，与上述 $r$ 的限制矛盾。

## 7. 两个任意大小的因子

记 $D=\gcd(n,j^2-1)$。因为 $(j-1)(c-1)+(j^2-1)=n(j-1)$，所以 $D\mid(j-1)(c-1)$。又 $B^2\mid(j-1)(c-1)$，且 $D,B,n-1$ 两两互素。已知 $n-1\mid3(j-1)(c-1)$，合并并使用 $4(j-1)(c-1)<n(n-1)$ 可得

$$
 4 D B^2 < 3n,\qquad 3\nmid n-1\ \Longrightarrow\ 4 D B^2 < n.
$$

若 $j$ 为奇数，则 $8\mid D$。若还有 $3\mid n,3\nmid j$，则 $24\mid D$，故 $96B^2<n$。详见 [CubicLabelGCD](../Erdos699/CubicLabelGCD.lean)。

## 8. 合数中间因子的五次幂界

假设 (1) 成立，$P=p^a\mid B$。则 $P^5<n+4B^4$。若 $P^3\le 2B+2$，结论直接成立。否则令 $z=n-(2B+2)>0$，有 $P^3\mid z$。素数 $p$ 整除 $\binom n3$，故 Lucas 定理给出 $j\bmod P^3\le2B+2$。结合 $P\mid j-1$ 可写

$$
 u=(j\bmod P^3)-1,\qquad v=2B-u,\qquad 0\le u,v\le2B.
$$

两者都是 $P$ 的倍数，且 $j-1\equiv u,c-1\equiv v\pmod{P^3}$。因此 $(j-1)(c-1)\equiv uv\pmod{P^4}$。代入 $(1+2B+z)z=2B(j-1)(c-1)$ 得

$$
 z+2Bz\equiv2Buv,\qquad 2Bz\equiv4B^2uv\pmod{P^5}.
$$

所以正整数 $z+(4B^2-2B)uv$ 被 $P^5$ 整除。由 $uv\le B^2$ 便得所求。见 [CubicLabelFifth](../Erdos699/CubicLabelFifth.lean)。
