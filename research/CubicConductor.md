# 三阶反例的椭圆曲线导子与奇因子界

**证明状态**　整模型及其不变量由 Lean 证明。导子估计引用椭圆曲线理论，数值下界依赖 Cremona 曲线表的完备性和外部 Python 扫描，均未在 Lean 内验证。本文没有解决三阶原命题。

设 $3<j\le n/2$，且 $\binom n3$ 与 $\binom nj$ 没有共同奇素因子。记 $m_{\rm odd}$ 为正整数 $m$ 的奇部。我们得到以下依赖外部表的必要条件

$$
 32\,000\,128\,u^4<27n\qquad( u\mid n,\ u\text{ 为奇数}).
 \tag{1}
$$

更精确地，若 $e$ 是下文的三次式判别式，则 $e_{\rm odd}\ge250001$。这个界无需假设 $abc$、Szpiro 猜想、BSD 或广义黎曼猜想。它依赖下文所列的公开计算结果。

## 1. 整数归一化

从 [CubicCover.lean](../Erdos699/CubicCover.lean) 的 `i3_cover_coordinates` 取

$$
 G=\gcd(n,j),\quad n=GN,\quad j=GJ,\quad n-j=GK,\quad
 X=\frac{3JK}{n-1},\qquad q=\frac{2X(K-J)}{n-2}.
$$

有 $N=J+K=2^a d$，$d\in\{1,3\}$，$X$ 为正奇数，$q>0$，以及

$$
 4X^3=CN^2+3q^2,\qquad qG<3X,\qquad
 16CG^4<27n,\qquad C=\frac{4X^2(G^2X-3)}{(n-2)^2}.
 \tag{2}
$$

最后一个不等式来自 [CubicExclusion.lean](../Erdos699/CubicExclusion.lean) 的 `Cover.sharp`。设 $c=n-j$。原始整除条件和恒等式

$$
 jc(c-j)=2j(j-1)(j-2)-3(n-2)j(j-1)+(n-1)(n-2)j
$$

给出 $(n-1)(n-2)\mid jc(c-j)$，因而 $3\mid G^3q$。当 $3\mid G$ 时，由 $3JK=(n-1)X$ 得 $3\mid X$，再由 $(n-2)q=2X(K-J)$ 得 $3\mid q$。由于 $N$ 为偶数，(2) 还给出 $2\mid q$。写 $q=6t$。这里 $3\mid q$ 已由 [CubicThreeQ.lean](../Erdos699/CubicThreeQ.lean) 证明。

定义

$$
 H=dG,\qquad e=C/d^4,\qquad x=3X/d^2,\qquad y=27t/d^3.
$$

若 $d=3$，则 $3\mid n$ 且 $3\nmid j$。事实上若同时 $3\mid j$，由 `Cover.odd_divisor_split` 可知 $n$ 的全部奇部整除 $G$，与 $3\mid N$ 矛盾。[CubicOddSharp.lean](../Erdos699/CubicOddSharp.lean) 的 `Cover.Data.large_factor` 给出 $81\mid C$ 且 $3\mid X$。写 $X=3x$，则 $JK=(n-1)x$，且 $J,K$ 都是模 3 的单位，故 $3\nmid x$。两种情形下 $H,e,x,y$ 都是正整数，满足

$$
 n=H2^a,\quad 16eH^4<27n,\quad
 4x^3=27e\,2^{2a}+4y^2,\quad x\text{ 为奇数},\quad
 3\mid x\Longrightarrow27\mid y.
 \tag{3}
$$

这里的 $H$ 正是 $2^{v_2(j)}n_{\rm odd}$，因为 $v_2(n)>v_2(G)$。直接代入 (2) 可得

$$
 e=\frac{108j^2c^2(j-1)(c-1)}{H^4(n-1)^3(n-2)^2}.
$$

这就是 [Plasma 的导子笔记](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_conductor) 中的 $D_0=\operatorname{Disc}P$。该笔记已给出同一 $j$-不变量的曲线和导子上界 $2^8\cdot3^6 D_0$。下面调整二次扭曲和整模型，使导子上界降为 $2e_{\rm odd}$。

[CubicLarge.lean](../Erdos699/CubicLarge.lean) 给出 $n>10^{15}$。由 $G^3<4N$ 得 $n^3<4N^4$，故 $N>3\cdot2^{35}$，$a\ge36$，又由 $4X^3\ge N^2$ 得 $X>2^{22}$。因 $2t<X$，所以

$$
 0<2^{19}\frac{y^2}{x^3}
 = 2^{19}\frac{27t^2}{X^3}<1.
 \tag{4}
$$

## 2. 整模型

对于满足 (3) 的 $x,y$，可选取 $s\in\mathbb Z$，使

$$
 48\mid s^2-x,\qquad 1728\mid s^3-3xs+2y.
$$

事实上若 $x$ 与 $1728$ 互素，取 $sx\equiv y\pmod{1728}$ 即可。用 $x^3\equiv y^2\pmod{1728}$ 先推出 $s^2\equiv x$，再用 $s^3-3xs+2y=s(s^2-x)-2(sx-y)$。若 $3\mid x$，则取 $27\mid s$，$sx\equiv y\pmod{64}$。同样的推理给出模 $64$ 的条件，而 $27\mid y$ 补足所需的 3 次幂。

由于 $s$ 为奇数，同时改变 $s,y$ 的符号可以使 $s\equiv1\pmod4$。取整模型

$$
 E:\quad V^2+UV=U^3+\frac{s-1}4 U^2
       +\frac{s^2-x}{48} U+\frac{s^3-3xs+2y}{1728}.
$$

按标准 Weierstrass 不变量公式，

$$
 c_4(E)=x,\qquad c_6(E)^2=y^2,\qquad
 \Delta(E)=\frac{x^3-y^2}{1728}=e\,2^{2a-8}.
 \tag{5}
$$

上述构造及 (3) 至 (5) 所需的整数估计见 [CubicConductor.lean](../Erdos699/CubicConductor.lean) 的 `Erdos699I3.i3_integral_curve`。

## 3. 局部导子及曲线表

**从本节起使用 Lean 以外的结果。** 由于 $c_4(E)$ 为奇数且 $2\mid\Delta(E)$，(5) 在 2 处极小并且有乘法约化，故导子的 2 次指数为 1。由 Ogg–Saito 公式，任意素数处的导子指数均不超过极小判别式的赋值，而极小判别式的赋值至多等于 (5) 的赋值。于是

$$
 N_E\mid 2e_{\rm odd},\qquad
 -v_2(\mathfrak j(E))=v_2(\Delta(E))\ge64,
 \qquad \mathfrak j(E)=\frac{c_4(E)^3}{\Delta(E)}.
 \tag{6}
$$

可参见 Silverman [《The Arithmetic of Elliptic Curves》第二版](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf) 第 VII 章第 5 节及附录 C 第 16 节，另见 [LMFDB 导子定义](https://www.lmfdb.org/knowledge/show/ec.conductor)。这里没有假设整模型在奇素数处已经极小。

[Cremona 的曲线数据](https://johncremona.github.io/ecdata/) 为每个有理同构类列出一个方程。[LMFDB 的完备性说明](https://www.lmfdb.org/knowledge/show/rcs.cande.ec.q) 确认导子严格小于 $500000$ 的范围已经覆盖。[可靠性说明](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q) 解释了其数学与计算依据。模性定理保证有理椭圆曲线对应权 2、平凡特征且傅里叶系数有理的新形式。模符号算法枚举相应同源类，再补齐每个同源类内的所有有理同构类。首条曲线是否最优、曲线的秩和生成元均与此处检验无关。

这是有完备性论证的公开枚举，依赖原算法及实现的正确性。下述程序可复核该发布版的内容和扫描结果，不能从零验证所有新形式及同源类均已找到。本文没有为整个枚举提供独立的机器可检验证书。

由 (4)，曲线必须满足 $0<2^{19}c_6^2<c_4^3$。这个条件只取决于 $c_6^2/c_4^3=1-1728/\mathfrak j$，对有理同构保持不变。程序对全部 3,064,705 个同构类重算这两个不变量，得到 350 个满足条件的同构类。其中 $\max(0,-v_2(\mathfrak j))$ 的最大值是 48，由 Cremona 标签 `182790g1` 和 `182790m2` 达到。由 (6) 得 $N_E\ge500000$。故 $e_{\rm odd}\ge250000$，又因其为奇数而有 $e_{\rm odd}\ge250001$。

若 $u\mid n$ 且 $u$ 为奇数，则 $u\mid H$。当 $H$ 为奇数时，$G$ 为奇数，由 `Cover.Data.mod_eight` 的同余 $C+3\equiv3G^2\pmod8$ 得 $8\mid C$，从而 $8\mid e$。若 $H$ 为偶数，则 $2u\mid H$。故两种情形都有 $8e_{\rm odd}u^4\le eH^4$，结合 (3) 得到 (1)。

## 4. 重现扫描

[检查程序](check_cubic_conductor.py) 只用 Python 标准库。联网下载固定版本的 50 个 `allcurves` 文件共 118,184,327 字节。首次运行可用以下命令，缓存完成后移除 `--download` 即可离线复核。

```sh
python3 check_cubic_conductor.py /tmp/cremona-allcurves --download
```

数据固定于 [ecdata 的 6fedd3ab 版本](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves)。程序按导子区间递增的顺序连接原始字节并核对 SHA-256，同时检查[官方总表](https://johncremona.github.io/ecdata/table.html)的两项总数。实测 Linux、CPython 3.15.3 的离线扫描耗时约 7.4 秒，进程最高常驻内存约 41 MiB。预期输出如下。

```text
SHA-256 53f87e199e071f5427bd6493a77858ce9336495ce40b6265e16b3b705f81e468
curves 3064705  isogeny classes 2164260  near 1728 350
maximum pole order 48  labels 182790g1 182790m2
```

这个论证排除了所有判别式奇部较小的反例。随着 $e_{\rm odd}$ 增大，(6) 允许导子无界增大，表内检验不能控制该范围。
