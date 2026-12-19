# Erdős 第 699 题在第三阶的有理数逼近限制

**证明状态**　第一条有理斜率界、高位进位推论和第 7 节的平方行界已通过 Lean。其余推导的范围见下方的形式化说明。

设 $4\le j\le n/2$，并称 $(n,j)$ 为坏对，如果
$\binom n3$ 和 $\binom nj$ 没有共同的奇素因子。
本文证明坏对必须满足的几个定量限制。它们没有排除全部坏对。

这里的「活跃素数」指整除 $\binom n3$ 的奇素数。低位条件与素数幂分组沿用
[Plasma AI 的第三阶研究指南](https://erdosproblems.ai/wiki/research/erdos_699/remaining/index_three)
及其[分组证明](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups)。
下文重证所需的基础事实，给出有理斜率的两个多项式和高位推论。
第 1 至 6 节及 (13) 只用整数代数、Lucas 定理和二次互反律的第二补充律。第 7 节末的推论另用已由 Lean 内核核验的小赋值排除结果。

## 结论

**定理 1**　设 $(n,j)$ 是坏对。对任意整数 $q\ge1$ 和 $0\le a\le q/2$，有


$$
\begin{aligned}
 n\ge 2^{18}q^6 &\quad\Longrightarrow\quad
 |qj-an|>\frac{n^{2/3}}2,\\
 n\ge 2^{60}q^{24} &\quad\Longrightarrow\quad
 |qj-an|>\frac{n^{4/5}}{256q^{1/5}}.
\end{aligned}
\tag{1}
$$


在中心附近另有


$$
 n\ge 2^{30}\quad\Longrightarrow\quad
 n-2j>\frac{n^{5/6}}6.
\tag{2}
$$


**推论 2**　若 $P\le n$ 是某个活跃素数的正整数次幂，令
$q=\lfloor n/P\rfloor$，则


$$
\begin{aligned}
 n\ge 2^{18}q^6 &\quad\Longrightarrow\quad
 n\bmod P>\frac{n^{2/3}}{2q},\\
 n\ge 2^{60}q^{24} &\quad\Longrightarrow\quad
 n\bmod P>\frac{n^{4/5}}{256q^{6/5}}.
\end{aligned}
\tag{3}
$$


特别地，设 $n=\delta X^k$，其中 $X$ 为正整数，$\delta\in\{1,2\}$。
若 $Q$ 是整除 $X-1$ 的素数幂，则


$$
\begin{array}{ll}
 Q<\sqrt{32}\,n^{5/12} & (k=2),\\
 Q<2^{12/k}n^{23/(24k)} & (k=3,4).
\end{array}
\tag{4}
$$


### 形式化范围与文献对照

- [CubicRational.lean](../Erdos699/CubicRational.lean) 中的
  `i3_rational_bound`、`i3_active_power_bound` 分别证明了 (1)、(3) 的第一条。
  自然数接口用 $n^2<8|qj-an|^3$ 表达前者，无须假设分数已约分。
  `i3_near_third` 给出 $a=1,q=3$ 的特例。
- [CubicCenter.lean](../Erdos699/CubicCenter.lean) 中的
  `i3_center` 证明 $n^5<2500(n-2j)^6$，直接蕴含 (2)。
  [CubicEdge.lean](../Erdos699/CubicEdge.lean) 中的
  `i3_edge` 证明 $n^4<192j^5$，处理了 (1) 第二条的零斜率。
- [CubicRational.lean](../Erdos699/CubicRational.lean) 中的
  `i3_square_cofactor`、`i3_square_power` 证明了第 7 节的 (13)。
  `i3_square_predecessor` 直接给出该节最后两类行所需的公共素数。
- (1)、(3) 第二条的一般情形、第 6 节对 (4) 的推导和第 3 至 5 节的多项式论证仍为纸笔证明。
  已形式化的中心界采用独立证明。

[Plasma AI 的分组证明第 8 节](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups)
讨论固定倍数的 $n^{3/4}$ 边缘区与中心区，给出有效有限性。
[Foundation-0 的第三阶化简](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/frontier/README.md)
也使用相邻整数的素数幂分组，其[逼近论证](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/approximation/README.md)
以分组参数的比值逼近一个立方根。在上述资料中未找到 (1) 对增长分母 $q$
的同一显式结论。这里不主张优先权。

## 1. 低位条件和三组因子

若 $p^b\Vert n-r$，其中 $p$ 为奇素数且 $r\in\{0,1,2\}$，
则除 $p^b=3$ 外，$p$ 都活跃。由 Lucas 定理，坏对满足
$j\bmod p^b\le r$。对 $r=2$，这条结论在 $p^b=3$ 时也自动成立。
对任一活跃素数 $p$，同样有


$$
 j\bmod p^s\le n\bmod p^s\qquad(s\ge1).
\tag{5}
$$


先说明 $4\mid n$ 且 $j<n/2$。若 $n$ 为偶数，则
$n-1\ge7$ 为奇数，有活跃素因子 $p$。
当 $j=n/2$ 时，$j\bmod p=(p+1)/2>1$，不可能。
若 $n$ 为奇数，则 $n\mid3j$，只可能有 $j=n/3$。
这时 $n-2$ 为奇数且与 3 互素，任取素因子 $p\ge5$，
$3j=n$ 迫使 $p\mid3r-2$ 对某个 $r\in\{0,1,2\}$ 成立，矛盾。
若 $n\equiv2\pmod4$，则 $(n/2)\mid3j$，所以只剩 $j=n/6,n/3$。
此时 $n-1$ 与 3 互素，故 $n-1\mid j(j-1)$。
分别乘以 $6^2,3^2$ 后在模 $n-1$ 下得到 $n-1\mid5$ 或 $n-1\mid2$，均不可能。

记


$$
 n=2^h u\quad(u\text{ 为奇数}),\qquad
 z=n-2,\qquad M=z/2,\qquad
 \lambda=\frac{n-1}{\gcd(n-1,j(j-1))}.
$$


低位条件给出 $u\mid3j$、$\lambda\in\{1,3\}$。
因 $M$ 为奇数且与 $n-1$ 互素，有 $\gcd(2\lambda,M)=1$。
把 $M$ 的每个完整素数幂 $p^b\Vert M$ 按 $j\bmod p^b=r$
放入第 $r$ 组，记各组乘积为 $C_0,C_1,C_2$，允许空积为 1。
三者两两互素且 $C_0C_1C_2=M$。

每组均满足


$$
 C_r^2<6n.
\tag{6}
$$


事实上，写 $C=C_r,\ E=z/C$，则 $j=kC+r$ 且 $1\le k\le E/2$。
因 $EC\equiv-1\pmod{n-1}$，可知
$n-1\mid\lambda(Er-k)(E(r-1)-k)$。
两个因子都非零，其乘积的绝对值小于 $2E^2$。
因此 $C^2<6z^2/(n-1)<6n$。

## 2. 第一条距离下界

令


$$
 w=qj-a(n-1),\qquad W=|w|,\qquad y=\frac{w(w-q)}{n-1}.
$$


由 $n-1\mid\lambda j(j-1)$ 得 $\lambda y\in\mathbb Z$。
以下模 $M$ 的有理数运算都只涉及与 $M$ 互素的分母。
记


$$
 y_r=(qr-a)(qr-a-q)\quad(0\le r\le2).
$$


因为 $n-1\equiv1\pmod M$，有 $C_r\mid\lambda(y-y_r)$。
下面假设 $n\ge2^{18}q^6$，并说明 $y$ 与三个 $y_r$ 均不相等。

- 当 $a>0$ 时，$y_1=-a(q-a)\le-1$，而 $y\ge-q^2/(4(n-1))>-1$。
  当 $a=0$ 时，$w=qj>q$ 且 $y_0=y_1=0<y$。
- 当 $q=2a$ 时，$y=y_0=y_2$ 将推出
  $(n-2j)^2=3n-2\equiv2\pmod4$，不可能。
- 其余情况下，若 $y=y_0$，则
  $C_1\mid qa$ 且 $C_2\mid q(q-2a)$。
  若 $y=y_2$，则 $C_0\mid q(q-2a)$ 且 $C_1\mid q(q-a)$。
  所用差值分别有因子 $2\lambda$，已由互素性约去。
  在每种情况下，这两组的乘积整除两项的最小公倍数，因而至多为 $q^3$。
  结合 (6) 得 $n/4\le M<q^3\sqrt{6n}$，与假设矛盾。

于是


$$
 M\mid\prod_{r=0}^2\lambda(y-y_r),\qquad
 M\le(3|y|+6q^2)^3.
$$


由 $M\ge n/4$、$n^{1/3}\ge64q^2$ 和 $y\ge-q^2/(4(n-1))$ 得


$$
 y>n^{1/3}/8,\qquad W>2q,\qquad y\le 2W^2/n.
\tag{7}
$$


这里若 $W\le2q$，则 $|y|\le6q^2/(n-1)$，故可排除。
以下给出 (1) 第一条中常数 $1/2$ 的整数证明。令
$\Delta=|qj-an|$、$P_r=w(w-q)-(n-1)y_r$。
上面已排除任一 $P_r=0$。每个 $3P_r$ 都是 $n-1$ 的倍数，且


$$
 P_r\equiv q(j-r)\big(q(j+r-1)-2a\big)\pmod{n-2}.
$$


因 $M$ 为奇数且 $j(j-1)(j-2)$ 为偶数，三组因子给出
$n-2=2M\mid j(j-1)(j-2)$。与模 $n-1$ 的整除性合并得


$$
 (n-1)^3(n-2)\mid 27 P_0P_1P_2.
$$


反设 $8\Delta^3\le n^2$。记
$X=\max(4\Delta^2,64nq^2)$，则 $X^3\le n^4$。
由 $|w|,|w-q|\le\Delta+q$、$|y_r|\le 2q^2$、
$(\Delta-16q)^2\ge0$ 和 $n\ge240$ 得


$$
 16|P_r|\le16(\Delta+q)^2+32(n-1)q^2
 \le17\Delta^2+33nq^2\le\frac{305}{64}X<\frac{24}{5}X.
$$


又 $15n\le16(n-2)$，故


$$
 3n^4\le4(n-1)^3(n-2)\le108|P_0P_1P_2|
 \le108(3X/10)^3\le\frac{2916}{1000}n^4,
$$


矛盾。至此得到 (1) 的第一条。

## 3. 两个多项式

以下记


$$
\begin{aligned}
 b&=a(q-a),& e&=q-2a,& t&=3a-2q,& D&=t(t+q),\\
 C&=b(2q-a),& A&=y-3b,& B&=ty+C.
\end{aligned}
$$


定义


$$
\begin{aligned}
 F&=y^2-2(q^2-3b)y-4bew+C(q-3a),\\
 L&=B(B+qA)-DF,\\
 G&=yA^2+(qA+2B)Aw+B^2+zL.
\end{aligned}
\tag{8}
$$


它们满足


$$
 M\mid\lambda^2F,\qquad M^2\mid\lambda^3G.
\tag{9}
$$


为证明第一条，令 $p(w)=w(w-q)$ 和
$f(w)=(w+a)(w+a-q)(w+a-2q)$。
三组因子给出 $f(w)\equiv0\pmod M$。
又 $y\equiv p(w)\pmod M$，代入 $y=p(w)$ 时直接展开可得


$$
 F=f(w)(w+q-3a),\qquad wA+B=f(w).
$$


故 $F\equiv wA+B\equiv0\pmod M$。
使用 $w(w-q)=(1+z)y$，得到精确恒等式


$$
 G=(wA+B)^2+z(L-yA^2).
$$


在模 $M$ 下，
$L\equiv(-wA)(q-w)A\equiv yA^2$，从而第二条成立。
两个分母分别由 $\lambda^2,\lambda^3$ 清除。

### 中心的更强界

直接取 $q=2,a=1$，置 $d=n-2j$。此时


$$
 y=\frac{d^2-1}{n-1}>0,\qquad
 G=(y-3)(y^2-2y+4z-3).
$$


第一因子因模 4 的平方剩余非零，第二因子为正。
若 $n\ge2^{30}$ 且 $y\le x=n^{2/3}/16$，则
$|G|\le(x+3)(x^2+4n)\le2x(x^2+4n)\le n^2/1024$。
这与 $n^2/16\le M^2\le27|G|$ 矛盾。
故 $d^2=1+(n-1)y>n^{5/3}/32$，证明了 (2)。

## 4. 第二条距离下界的主估计

可以先约分 $a/q$。约分后的下界乘回公因子只会增强 (1)，
因此本节取 $\gcd(a,q)=1$。当 $q=2a$ 时，由 (2) 即得结论。
以下设 $e\ge1$、$n\ge2^{60}q^{24}$，反设


$$
 W\le\frac{n^{4/5}}{128q^{1/5}}.
\tag{10}
$$


记 $\rho=q^4W/n,\ \sigma=qW^5/n^4$，则
$q\rho\le2^{-19},\ \sigma\le2^{-35}$。
由 (7)，有 $y>n^{1/3}/8\ge2^{17}q^8$。

在 (8) 中，$L$ 的 $y^2$ 项抵消，可以写成
$L=L_0+L_1y+4beDw$，其中


$$
 L_0=C(C-3qb)-DC(q-3a),\qquad
 L_1=t(C-3qb)+(t+q)C+2D(q^2-3b).
$$


由 $b\le q^2/4,\ |t|\le2q,\ |t+q|\le q,\ |C|\le q^3/2$，有


$$
 |L_0|\le2q^6,\quad |L_1|\le6q^4,\quad
 |4beD|\le2q^5,\quad |A|\le y,\quad |B|\le3qy.
$$


因此


$$
\begin{aligned}
 |G|&\le10y^3+7qy^2W+n(8q^4y+2q^5W),\\
 |G|/n^2&\le108\sigma+16\rho+2q\rho<1/432,
\end{aligned}
$$


其中第二行用到 (7) 与 $W<n$。
若 $G\ne0$，(9) 给出 $|G|\ge M^2/27\ge n^2/432$，故必有 $G=0$。

再记 $H=F/z,\ H_0=4bD/3$。由 (9)，$2\lambda^2H$ 是整数，
于是 $18(H-H_0)$ 也是整数。直接合并 (8) 中的项得


$$
\begin{aligned}
 G+3ewz(H-H_0)
 ={}&yA^2+B^2-12be^2w^2+z(L_0+L_1y)\\
 &+ew\big((28b-6q^2)y-3b^2+3C(q-3a)\big).
\end{aligned}
$$


右端绝对值至多
$10y^3+3q^4W^2+8nq^4y+8eq^2Wy$。
因 $G=0$、$3eWz\ge eWn$，由 (7) 可得


$$
 |H-H_0|\le80\sigma+35\rho<1/18.
$$


故 $F=H_0z$。为了消去这个等式，置


$$
 T=Dzy+3b(2q^2-7b)z-3ewy+9bew+3e(2q-3a)y-3be(2q-a).
$$


由以下恒等式可知 $(q-4a)(3q-4a)T=0$。
该恒等式可按 $y$ 的降幂展开核对。


$$
\begin{aligned}
 G={}&(F-H_0z)(y-3ew+21a^2-24aq+6q^2)\\
 &-12be^2\big(w^2-qw-(z+1)y\big)
 +\frac{2}{3}(q-4a)(3q-4a)T.
\end{aligned}
\tag{11}
$$


若 $D\ne0$，则 $|D|\ge1$，且


$$
 \frac{|T-Dzy|}{zy}
 \le \frac{3q^4}{y}+\frac{12qW}{n}+\frac{16q^2}{n}<1.
$$


这里用 $y\ge q^2,\ z\ge n/2$ 控制五个低阶项，
再用 $y>2^{17}q^8$ 及 $qW/n\le\rho$。
故此时 $T\ne0$。由于 $3q-4a>0$，只剩下 $q=4a$
或 $D=(q-3a)(2q-3a)=0$。约分后即为下节两个情形。

## 5. 两个特殊斜率

### 斜率 1/4

有 $F=y^2-14y-24w+21=20z$，且 $w=4j-n+1\equiv1\pmod4$。
因 $n-1$ 为奇数，可在模 8 下计算 $y$。
由 $y=w(w-4)/(n-1)$ 得 $y\equiv3\pmod4$，于是
$F\equiv4\pmod8$，而 $20z\equiv0\pmod8$，矛盾。

### 斜率 1/3

此时 $w=3j-n+1$，且


$$
 y=9j(j-1)/(n-1)-6j+n+2\in\mathbb Z,\qquad
 F=y^2-6y-8w=0.
$$


所以 $y$ 为偶数。令 $s=y/2-2$，由 (7) 有 $s>3$。
由 $w=y(y-6)/8$、$n-1=w(w-3)/y$ 得


$$
\begin{aligned}
 8n &= s^3-9s+16, & 16M &= s(s-3)(s+3),\\
 24j &= s(s-1)(s+5), & 24(j-1)&=(s+3)(s^2+s-8),\\
 12(n-j)&=(s-3)(s^2+s-8).
\end{aligned}
\tag{12}
$$


若奇素数 $p$ 同时整除 $n,j$，则 $s$ 模 $p$ 取值
$0,1,-5$ 之一，而 $s^3-9s+16$ 在这三处的值为
$16,8,-64$，矛盾。因 $u\mid3j$，可知 $u\mid3$。
若 $3\mid n$，则第一式给出 $s\equiv2\pmod3$，
此时 $s(s-1)(s+5)$ 不被 3 整除，矛盾。故 $n=2^h$。

若 $h$ 为奇数，则 $n\equiv2\pmod3$，由 (12) 可知 $3\mid s$。
令 $v=v_3(M)$。此时


$$
 v=v_3(s)+v_3(s-3)+v_3(s+3)\ge3.
$$


由 (12)，$j,j-1,n-j$ 的 3 进赋值分别为
$v_3(s)-1,v_3(s+3)-1,v_3(s-3)-1$，都小于 $v$。
但 $j\bmod 3^v\le2$ 且 $n\equiv2\pmod{3^v}$，
这三个数至少一个应被 $3^v$ 整除，矛盾。

若 $h$ 为偶数，任一 $p\mid M=2^{h-1}-1$ 的素因子都满足
$2^{h-1}\equiv1\pmod p$。因 $h-1$ 为奇数，2 是模 $p$
的平方，故 $p\equiv\pm1\pmod8$。所以 $M$ 的所有正因子
都模 8 余 $\pm1$。若 $s$ 为奇数，由 $16\mid s(s^2-9)$
得 $s\equiv3,5\pmod8$，但 $s\mid M$。
若 $s$ 为偶数，则 $8\mid s$，而 $s+3\equiv3\pmod8$
且 $s+3\mid M$。两种情况均矛盾。

至此反设 (10) 已被排除。由 $a\le q/2$、$n\ge2^{60}q^{24}$，
得到 $|qj-an|\ge W-a>n^{4/5}/(256q^{1/5})$，完成定理 1 的证明。

## 6. 高位进位和幂次行

写 $n=qP+r,\ j=aP+s$，其中 $0\le r,s<P$。
由 (5) 有 $s\le r$，并由 $j\le n/2$ 得 $0\le a\le q/2$。
故


$$
 |qj-an|=|qs-ar|\le qr.
$$


这与定理 1 合用即得 (3)。

现在设 $n=\delta X^k$ 如推论 2，且 $Q=p^b\mid X-1$。
若 $p=2$，则 $X$ 为奇数，$4\nmid n$，已被排除。
若 $p$ 不活跃，则因 $Q\mid n-\delta$，必有 $Q=3$，(4) 显然成立。
余下可取 $P=Q^k$。令


$$
 d=\delta\left(\frac{X-1}{Q}\right)^k,\qquad
 R=n-dP=\delta\big(X^k-(X-1)^k\big)
 <k\delta^{1/k} n^{1-1/k}.
$$


若 $k=2$ 且 $d\le n^{1/6}/32$，则 $n\ge32^6$，
$dR<3n^{2/3}/32<n^{2/3}/8$。
特别地 $(d+1)R\le2dR<n$，故 $R<P$ 且 $d=\lfloor n/P\rfloor$。
因为 $n\ge2^{18}d^6$，这违反 (3) 第一条。
所以 $d>n^{1/6}/32$，由 $Q^2=P<n/d$ 得 (4) 第一条。

若 $k=3,4$ 且 $d\le n^{1/24}/2^{12}$，则
$n\ge2^{288}d^{24}$ 且 $R<5n^{3/4}$。
因此 $(d+1)R\le2dR<n$，仍有 $R<P$ 且 $d=\lfloor n/P\rfloor$。
而


$$
 \frac{n^{4/5}}{256d^{6/5}}
 \ge 2^{72/5-8}n^{3/4}>R,
$$


与 (3) 第二条矛盾。故 $d>n^{1/24}/2^{12}$，由 $Q^k=P<n/d$
得到 (4) 第二条。

这些推论只能在存在满足大小或余数条件的活跃素数幂时排除相应的行。
仍需处理所有活跃素数幂都避开上述区间的情形。

## 7. 平方行中素数幂的加强界

设 $n=\delta X^2$，其中 $\delta\in\{1,2\}$。若 $X=DQ+1$，其中 $Q=p^b$
是素数幂，则每个坏对都满足

$$
 X<2^8D^4,\qquad Q^8<2^{16}n^3.                         \tag{13}
$$

第二个不等式将 (4) 平方行中的指数降为 $3/8$。
[Foundation-0 的两倍平方行研究](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/cubic/README.md)
也研究了 $X\pm1$ 的同余分组。那里的界适用于共享余数的素数幂乘积。
这里限制为 $X-1$ 的单个素数幂，因而可同时使用模 $Q$ 和模 $Q^2$ 的高位条件。

反设 $X\ge2^8D^4$。由 $4\mid n$ 知 $X$ 偶、$D$ 奇，且 $Q>8D$。
这也排除了 $Q=1,3$，故 $p$ 是活跃素数。在

$$
 n=\delta D^2Q^2+2\delta DQ+\delta,\qquad j=aQ^2+tQ+r
$$

中按 $Q$ 进制展开 $j$。因 $2\delta DQ+\delta<Q^2$，由 (5) 和 $2j\le n$ 得

$$
 0\le r\le\delta,\qquad 0\le t\le2\delta D,\qquad
 0\le 2a\le\delta D^2.
$$

记 $B=tD-2a$、$C=a+\delta(a-tD+rD^2)$。代入 $DQ=X-1$ 得

$$
 \delta D^2 j=a(n-1)+\delta B X+C.
$$

因此由 $n-1\mid3j(j-1)$ 及 $\delta X^2\equiv1\pmod{n-1}$ 得

$$
 n-1\mid 3(LX+H),\qquad
 L=\delta B(2C-\delta D^2),\qquad H=\delta B^2+C(C-\delta D^2).
$$

上面的数码界给出 $|B|\le4D^2$、$|C|,|C-\delta D^2|\le5\delta D^2$，
故 $|L|,|H|\le80\delta D^4$。由 $X\ge2^8D^4$ 得
$3|LX+H|<\delta X^2-1=n-1$，所以 $LX+H=0$。又 $|H|<X$，可知 $L=H=0$。
若 $B\ne0$，则 $2C=\delta D^2$，由 $H=0$ 推出 $4B^2=\delta D^4$，
与 $D$ 为奇数矛盾。故 $tD=2a$。

由 $tD=2a$ 得 $D^2j=a(X^2-1)+rD^2$。若 $a=0$ 则 $j=r\le2$，不可能。
令

$$
 m=n+\delta-3,\quad T=\delta D^2,\quad S=(3-2\delta)a+rT.
$$

于是 $Tj\equiv S\pmod m$。因 $m$ 等于 $n-1$ 或 $n-2$，
低位整除条件给出 $m\mid3j(j-1)(j-2)$，从而

$$
 m\mid 3S(S-T)(S-2T).
$$

由于 $0<a\le T/2$，且 $3-2\delta=\pm1$，三个因子都非零。
由 $0\le r\le2$ 得每个因子的绝对值至多为 $5D^2$。
故 $X^2-2\le m\le375D^6$，与 $X\ge2^8D^4$ 矛盾。
最后将 $(DQ)^4<X^4<2^8D^4X^3$ 约去 $D^4$ 并平方，即得 (13) 的第二条。

**推论**　对任意素数 $p$ 和非负整数 $b$，若 $n=(p^b+1)^2$ 或
$n=2(p^b+1)^2$，则每个 $3<j\le n/2$ 都有满足原题要求的公共奇素数。
事实上，若有坏对，取 $D=1$，由 (13) 得 $X<2^8$，于是 $n<2^{17}$。
但 [CubicValuation.lean](../Erdos699/CubicValuation.lean) 中的
`i3_two_power` 已证明 $2^{18}\mid n$，矛盾。
