# Index four of Erdős 699. Sharp bounds from plane polynomial multiplicities

This is a mathematical argument with a small independent arithmetic checker. It has **not** been formalized in Lean. It leaves an unbounded range of possible counterexamples.

The [Plasma research overview](https://erdosproblems.ai/wiki/research/erdos_699/remaining) gives the product bound $uv<4n^{5/6}$ at index four and links to its proof. Its [index-five obstruction](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/five_curve_obstruction) motivates the use of Bézout certificates. We refine the exponent region at index four and give an optimality statement for this particular polynomial method. The proof below uses the [row divisibility theorem](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/indices_4_5_row_zero) only to ensure that one distinguished power occurs at $n$. The stronger Lean theorem `Erdos699.Row.four` in this project also suffices.

## Statement

Suppose $4<j\le n/2$, $n\ge 2^{256}$, and no prime $p\ge4$ divides both binomial coefficients $\binom n4$ and $\binom nj$. Among $n,n-1,n-2,n-3$ choose the locations of the maximal powers of $2$ and $3$. They are distinct and one occurs at $n$. Write

$$
 n=P U,\qquad n-t=R V,\qquad t\in\{1,2,3\},
$$

where $P$ and $R$ are the selected powers, in either order. Both are at least $n^{1/10}$. Put $K=2^{102}$.

| $t$ | Necessary inequalities |
|---|---|
| $1$ | $U^6V^6\le K n^5$, $U^{10}V^7\le K n^7$, $U^8V^4\le K n^5$, $U^7V^2\le K n^4$ |
| $2$ | $U^6V^4\le K n^3$, $U^5V^2\le K n^2$, $U^3\le K n$ |
| $3$ | $U^6V^3\le K n^2$, $U^4V\le K n$ |

The constant is deliberately uniform. The known product estimate has a much better constant. The new content is in the exponents.

To state optimality, let $S_r=\{(s,r-s):0\le s\le r\}$ and $m_r(F)$ be the minimum order of vanishing of a nonzero plane polynomial $F$ on $S_r$. In the listed inequalities replace $U,V$ by $n^\alpha,n^\beta$, set $K=1$, and require $\alpha,\beta\ge0$. The resulting polygon is **exactly** the set of profiles for which every nonzero $F\in\mathbf C[x,y]$ has

$$
\deg F\ \ge\ \alpha m_0(F)+\beta m_t(F)+\sum_{r\ne 0,t}m_r(F).
$$

This describes the limitation of using only minimum multiplicities on whole rows. It makes no assertion that any profile is attained by an actual counterexample.

## The product argument

Let $M_r$ be the part of $n-r$ coprime to $6$. The four $M_r$ are pairwise coprime. For every $p^e\Vert M_r$ we have $p\ge5$. The lowest base-$p$ digit of $n$ is $r<4$, hence $p\mid\binom n4$. By the assumption and Lucas's theorem, all the low $e$ digits of $j$ are at most those of $n$ in the corresponding positions. Thus $j\equiv s\pmod{p^e}$ with $0\le s\le r$.

Set $x=j$, $y=n-j$. Taylor expansion at $(s,r-s)$ in integral coefficients gives, for each $F\in\mathbf Z[x,y]$,

$$
\prod_{r=0}^3 M_r^{m_r(F)}\mid F(x,y).
$$

An unselected power of either small prime at any position divides a nonzero difference of positions of absolute value at most three. Hence

$$
M_r\ge\frac{n}{12\prod_{\text{powers selected at }r}p^{e_p}}.
$$

Use $A=xy$, $B=(x-1)(y-1)$, $L=x-y$, and write $N=x+y$, $Z=xy$. Define

$$
\begin{aligned}
Q&=N^2-Z-3N+2, & E&=-N^2+3Z+N,\\
C&=x^2+2xy-2y^2-5x+4y, &
D&=2x^2-2xy-y^2-4x+5y,\\
W&=9Z^2+(-12N^2+33N-27)Z+2N^2(N-1)(N-2).
\end{aligned}
$$

The products have the following degrees and row multiplicities. Each entry is a direct Taylor expansion checked by `verify_quartic.py`.

| Product | Degree | $(m_0,m_1,m_2,m_3)$ |
|---|---:|---|
| $A^3B^2 Q$ | 12 | $(6,6,4,3)$ |
| $A^4B^2 W$ | 16 | $(10,7,5,4)$ |
| $A^3B CD$ | 12 | $(8,4,4,3)$ |
| $A^2 L CD$ | 9 | $(7,2,3,2)$ |
| $A^2B E$ | 8 | $(5,4,2,2)$ |
| $A E$ | 4 | $(3,2,0,1)$ |
| $A^2B$ | 6 | $(4,3,2,1)$ |

Every displayed product of degree $d$ has absolute value at most $2^8 n^d$ on this domain, by the triangle inequality and $0\le Z\le n^2/4$. The factors $A,B,Q$ are positive and $E<0$ since $n\ge10$.

First apply the product in the first row. If the selected powers were at the same position then their product would be at most $n$, with multiplicity at most six. Consequently $n^{19}\le 2^8 12^{19}n^{12+6}$, impossible. One position is zero by the cited row theorem ($4\mid n$ or $9\mid n$ gives a unique maximal power there). At distinct positions the same argument gives

$$
n^7\le 2^8 12^{19} P^6 R^6 < 2^{84}P^6 R^6.
$$

Each of $P,R$ is at most $n$, so each is at least $n^{1/10}$ for $n\ge 2^{256}$.

When the remaining factors are nonzero, use $M_0\ge U/3$, $M_t\ge V/3$ and $M_r\ge n/12$ otherwise. Since the sum of multiplicities is at most 26, the constant $2^8 12^{26}<K$ suffices. The first row of the table applies for all $t$. Rows two through four give the other inequalities at $t=1$, rows five and six apply at $t=2$, and row seven applies at $t=3$.

## Exceptional zeros

Only $t=1$ requires this section. If $L=0$ then $n$ is even. The odd coprime integers $n-1$ and $n-3$ cannot both be powers of three, so one has a prime divisor $p\ge5$. For the corresponding $r=1$ or $3$, the residue $j\equiv(p+r)/2\pmod p$ is greater than $r$, a contradiction.

For the other factors, we use a short divisibility calculation in quadratic rings. For $T=a+b\sqrt d$ let $v_p(T)=\min(v_p(a),v_p(b))$. Put $e=2+\sqrt3$ and $f=3+\sqrt8$. The depths of $e^{12}-1$ at $2,3$ are $3,1$ and those of $f^{12}-1$ are $2,2$. For a coefficient vector $T$ of depth $h\ge1$ ($h\ge2$ at $2$), binomial expansion gives

$$
v_p((1+T)^m-1)=h+v_p(m),\qquad m\ge1.
$$

Indeed an exponent prime to $p$ preserves depth, since the linear term is strictly lowest. Taking a $p$-th power increases depth by one, for the same reason. Applying this to the twelfth powers shows that for $g=e$ or $f$,

$$
g^m\equiv1\pmod{p^b}\quad\Longrightarrow\quad p^b\le p^3 m,\qquad p\in\{2,3\}.
$$

If $W=0$, its discriminant in $Z$ is $9(n-3)^2(8(n-1)^2+1)$. Thus $z^2-8(n-1)^2=1$ with $z>0$, and $z+(n-1)\sqrt8=f^k$ for $k\ge1$. For completeness, multiplication by $3-\sqrt8$ decreases the positive second coefficient $m$ to $3m-z\in[0,m)$, proving this by descent. Hence $f^{2k}\equiv1\pmod R$ and $R\le54 k$. Here $2^k<6n$.

If $C D=0$, either discriminant as a quadratic in $x$ with $y=n-x$ is $3((2n-5)^2+2)$. Thus $X=2n-5$ satisfies $X^2-3Y^2=-2$ for a positive integer $Y$. The positive solutions have $X+Y\sqrt3=(1+\sqrt3)e^k$ for $k\ge0$. Indeed except at $(1,1)$ we have $Y\ge3$, and multiplication by $2-\sqrt3$ gives positive coefficients $(2X-3Y,2Y-X)$ with smaller second coefficient. Here $k\ge2$ and $2^k<6n$.

Write $P=p^a$. From $3(Y^2-9)=4n(n-5)$ and $\gcd(Y-3,Y+3)\mid6$, choose $\sigma\in\{1,-1\}$ with $\sigma Y\equiv3\pmod{p^{a-2}}$. We also have $X\equiv-5\pmod{p^a}$. Consequently

$$
X+\sigma Y\sqrt3\equiv -5+3\sqrt3=(1+\sqrt3)e^{-2}
\pmod{p^{a-2}}.
$$

The left hand side is either $(1+\sqrt3)e^k$ or $-(1+\sqrt3)e^{-k-1}$. Multiplying by $1-\sqrt3$ to cancel $1+\sqrt3$ loses at most one power of $p$. Multiply by $e^2$ and square. Then $e^m\equiv1\pmod{p^{a-3}}$ for $m=2(k+2)$ or $2(k-1)$, since $e$ is a unit. It follows that $P\le1458(k+2)$.

In either case put $h=\lfloor\log_2 n\rfloor\ge256$. The bound $2^k<6n$ gives $k+2<h+6$. But $n^{1/10}\ge 2^{h/10}>1458(h+6)$, by checking $h=256$ and comparing ratios thereafter. This contradicts the lower bound for the relevant selected power.

## Bézout certificates for all degrees

The following certificate proves optimality of the inequalities for the stated multiplicity method. Use the additional polynomials

$$
\begin{aligned}
G&=-2x^2-xy-2y^2+4x+4y, & H&=x^2-2y^2-3x+4y,\\
I&=x^2+xy-y^2-3x+2y, & J&=x^2+3xy+y^2-4x-4y+3.
\end{aligned}
$$

Let $u=x-1$, $v=y-1$, and $R_i=x+y-i$. In this table the degree of the product $T$ is $d$. The corresponding polygon vertex is $(a/d,b/d)$.

| $t$ | $(d,a,b)$ | $T$ |
|---|---|---|
| 1 | $(12,0,10)$ | $R_1^5R_2^4R_3^3$ |
| 1 | $(18,7,8)$ | $xy(uv)^3G^5$ |
| 1 | $(32,14,12)$ | $(xy)^2uv(CD)^5Q^3$ |
| 1 | $(8,4,2)$ | $xuHD^2$ |
| 1 | $(7,4,0)$ | $xID^2$ |
| 2 | $(4,0,3)$ | $QJ$ |
| 2 | $(8,2,3)$ | $E^2QJ$ |
| 2 | $(6,2,1)$ | $E^2J$ |
| 3 | $(6,0,4)$ | $R_1^3R_2^2R_3$ |
| 3 | $(12,2,4)$ | $x^2u^4Q^3$ |
| 3 | $(4,1,0)$ | $LR_1^2R_2$ |

Give each grid point $z$ the weight $w_z=\operatorname{ord}_z T$, with two exceptions. For $(t,d)=(1,7)$ set both weights on $S_1$ to zero. For $(t,d)=(3,12)$ set the weights on $S_3$ to $(0,1,3,0)$ in order of increasing $x$.

Direct calculation gives $0\le w_z\le\operatorname{ord}_z T$, with row sums $a$ on $S_0$, $b$ on $S_t$, and $d$ on the other rows. Every conic factor in the certificate is nonsingular. For each distinct line or conic factor $B_0$ of $T$ one checks

$$
\sum_z w_z\operatorname{ord}_z B_0 \le d\deg B_0.
$$

These finite computations are checked with integer arithmetic by the accompanying script. For any irreducible polynomial $B_0$ not dividing $T$, the same inequality follows from projective Bézout over $\mathbf C$ and the local intersection bound $I_z(B_0,T)\ge\operatorname{ord}_z B_0\operatorname{ord}_z T$. Additivity now gives the inequality for every nonzero $F$. Taking minima on each row proves the desired bound at each certified vertex.

The polygons are downward closed. The listed vertices, together with the origin and their projections onto the axes, generate the polygons by convexity. The checker verifies this by intersecting the rational boundary lines. Conversely any nonnegative point outside a polygon violates the degree bound for its corresponding product in the first table. This establishes exactness.

## Verification

Run `python3 verify_quartic.py` with assertions enabled. Only the Python standard library is used. The script verifies the multiplicities, the nonsingularity and intersection tests, the vertices, the two unit-power calculations and numerical constants. The proof of the general statements, including the use of Bézout and Lucas, is the written argument above.
