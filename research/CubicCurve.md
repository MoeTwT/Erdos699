# Erdős 第 699 题第三阶的多项式下界与固定曲线

**证明状态**　本文是尚未用 Lean 形式化的数学论证。所需的初始整除条件见
[本项目的整数证明](../Erdos699/CubicEdge.lean) 中的
`Erdos699I3.i3_constraints`。下文的插值、几何论证和渐近结论均不属于该 Lean 定理。

称整数对 $(n,j)$ 为坏对，如果 $4\le j\le n/2$，且
$\binom n3,\binom nj$ 没有共同的奇素因子。这对应原题的门槛 $p\ge3$。

**边缘定理**　对任意固定的 $\varepsilon>0$ 与 $K>0$，满足

$$
                       j\le K n^{5/6-\varepsilon}
$$

的坏对只有有限多个。更一般地，在任一固定的平面代数曲线上，
不存在 $n\to\infty,\ j/n\to0$ 的坏对序列。

**多项式定理**　固定 $F\in\mathbf Z[X,Y]$，$r=\deg_Y F\ge1$。
对每个固定的 $\varepsilon,K>0$，只有有限多个坏对满足

$$
                     |F(n,j)|\le K n^{5r/6-\varepsilon}.
$$

特别地，对给定次数为 $r$ 的实代数数 $\theta$，只有有限多个坏对满足
$\lvert j/n-\theta\rvert\le K n^{-r/6-\varepsilon}$。
有理斜率 $\theta=a/q$ 对应 $|qj-an|$ 的 $5/6-\varepsilon$ 界。

**代数斜率的统一指数**　第 7 节进一步证明，对每个固定实代数数 $\theta$
和固定 $\varepsilon,K>0$，满足

$$
                   |j/n-\theta|\le K n^{-8/47-\varepsilon}
$$

的坏对只有有限多个。该指数与 $\theta$ 的次数无关。有理数情形仍以
上一段的 $1/6$ 指数较强。当 $n$ 的奇数部分为 $n^{o(1)}$ 时，
对任意固定实代数数也可取 $1/6$。这些结论不对随 $n$ 变化的多项式或斜率作统一断言。

第 1 至 4 节只用以下必要条件证明边缘定理和分组加强。

$$
 \begin{gathered}
 4\le j\le n/2,\qquad 4\mid n,\\
 n-1\mid 3j(j-1),\qquad n-2\mid j(j-1)(j-2).
 \end{gathered}                                                    \tag{1}
$$

这些条件也可由[低位数码论证](CubicFarey.md)直接得到。
第 5、7 节另用 [Plasma AI 的第三阶固定曲线有限性定理](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_curves)。
该已知定理还使用了 $j/n$ 的分母限制。
这些定理没有给出统一的行号上界，也没有排除 $j=n^{5/6+o(1)}$ 的序列。

## 1. 从五个点插值

令

$$
 m_1=\frac{n-1}{\gcd(n-1,3)},\qquad m_2=\frac{n-2}{2},\qquad
 U_{tr}=\gcd(m_t,j-r)\quad(t=1,2,\ 0\le r\le t).
$$

由 (1)，$m_t$ 整除 $\prod_{r=0}^t(j-r)$。
这两个模数互素，且 $m_2$ 为奇数，所以同一模数的任一素因子至多整除
其中一个因子。于是五个 $U_{tr}$ 两两互素，并且

$$
                    \prod_{r=0}^tU_{tr}=m_t.                       \tag{2}
$$

取 $0<\beta<5/6$ 且 $\beta>5/6-\varepsilon$。对充分大的正整数 $L$，
考虑以 $X^a Y^b$ 为单项式的多项式 $P$，其中 $a,b\ge0$ 是整数且
$a+\beta b<5L$。要求 $P$ 在 $(1,0),(1,1)$ 至少有 $3L$ 重零点，
在 $(2,0),(2,1),(2,2)$ 至少有 $2L$ 重零点。
这里重数至少为 $k$ 指展开式 $P(t+Z,r+W)$ 中总次数小于 $k$ 的项全部消失。

单项式数为 $25L^2/(2\beta)+O_\beta(L)$，可逐个 $b$ 求和得到。
齐次线性约束数至多为

$$
             2\binom{3L+1}{2}+3\binom{2L+1}{2}=15L^2+6L.
$$

因为 $25/(2\beta)>15$，存在非零有理解。清除分母后固定一个这样的
$P\in\mathbf Z[X,Y]$，与待检验的整数对无关。

在点 $(t,r)$ 的展开式中，$U_{tr}$ 同时整除 $n-t$ 和 $j-r$。
故 (2) 和重数条件给出

$$
                        m_1^{3L}m_2^{2L}\mid P(n,j).
$$

左边至少为只依赖 $L$ 的正数乘 $n^{5L}$。另一方面，若
$j\le K n^{5/6-\varepsilon}$，则最终 $j\le n^\beta$，每个单项式都为
$o(n^{5L})$。所以对所有充分大的这样的解都有 $P(n,j)=0$。

## 2. 固定曲线上极点的位置

假设存在满足 (1) 且 $n\to\infty,\ j/n\to0$ 的序列，全部落在某个固定的
非零多项式的零点集上。可选一个含有无穷多个序列点的几何不可约分支。
这里可以先取有理系数多项式。如果原多项式的系数在更大的特征零域中，
将其有限多个系数按它们张成的有理向量空间的一组基展开，取一个非零的有理分量即可。
几何分支与任一 Galois 共轭分支都包含这些有理点。两个不同的不可约平面曲线
只有有限多个公共点，故该分支在 $\mathbf Q$ 上有定义。

取该分支的光滑射影模型 $C/\mathbf Q$，记坐标函数为 $x,y$。
删去有限多个例外点后，序列提升为 $C(\mathbf Q)$ 上的点。
函数 $x$ 非常数，由 $n-1\le3j(j-1)$ 知 $y$ 也非常数。四个函数

$$
 x,\qquad y,\qquad f=\frac{3y(y-1)}{x-1},\qquad
 g=\frac{y(y-1)(y-2)}{x-2}                                        \tag{3}
$$

在这些点都取整数值。

令 $S$ 为这四个函数的全部几何极点的并集。存在一个整数线性组合
$\phi$ 的极点集恰是 $S$。例如使用系数 $1,k,k^2,k^3$，在每个极点取最高
极阶的局部首项，抵消只会发生在一个非零多项式的有限多个根处。只需让整数
$k$ 避开所有这些根。按 [Levin 的几何 Runge 定理（预印本定理 2）](https://arxiv.org/pdf/0805.1345#page=2)，
在数域 $\mathbf Q$、允许的地方只有无穷位时，若 $\phi$ 的极点有至少两个
Galois 轨道，则只有有限多个有理点使 $\phi$ 取整数值。因此 $S$ 恰为一个轨道。

$x,y$ 各自的极点集非空且 Galois 稳定，故都等于 $S$。各函数在这一轨道的
极阶分别处处相同。写 $D=\deg x,\ d=\deg y$，即各自极点除子的次数。
序列在紧黎曼曲面 $C(\mathbf C)$ 上有子列趋于 $x$ 的一个极点。
由 $y/x\to0$ 和局部 Laurent 展开，该点处 $y$ 的极阶严格小于 $x$ 的极阶。
故所有极点处都如此，尤其 $d<D$。

## 3. 两个纤维的迹和零点

对 $z\in\mathbf C$，定义

$$
 T(z)=\sum_{x(P)=z}e_P y(P),\qquad e_P=\operatorname{ord}_P(x-z).
$$

各纤维按重数计有 $D$ 个点，且 $y$ 在有限纤维上正则。
$T$ 是整函数。具体地，在 $z_0$ 上方的每一点，选局部参数 $w$
使 $x-z_0=w^{e_P}$，把 $y$ 展开为 $w$ 的幂级数。
对 $w^{e_P}=z-z_0$ 的全部根求和后只剩 $e_P$ 的倍数次项，
故在分支值处也全纯，值正是上式的加权和。
由所有极点处的严格极阶不等式，有 $T(z)=o(|z|)$ 当 $|z|\to\infty$。
Cauchy 估计给出 $T$ 为常数。

由于 $f,g$ 在有限纤维没有极点，$x=t$ 上必有
$y(P)=r\in\{0,\ldots,t\}$，其中 $t=1,2$。分子各根互异，因而

$$
                    \operatorname{ord}_P(y-r)\ge e_P.             \tag{4}
$$

设 $x=1$ 上取值 $y=1$ 的总重数为 $A$，$x=2$ 上取值 $y=2$
的总重数为 $B$。由 $T(1)=T(2)$，两个纤维的重数表为

| 纤维 | $y=0$ | $y=1$ | $y=2$ |
| --- | ---: | ---: | ---: |
| $x=1$ | $D-A$ | $A$ | $0$ |
| $x=2$ | $D-A+B$ | $A-2B$ | $B$ |

考察 $x+y-2$。它在每个极点处的极阶与 $x$ 相同，故零点总次数为 $D$。
在 $(x,y)=(1,1),(2,0)$ 上方，(4) 使其零点重数分别至少为相应的 $e_P$。
这两部分的和至少为 $A+(D-A+B)=D+B$，故 $B=0$。
再分别数 $y$ 和 $y-1$ 的零点，得到

$$
                            d\ge2D-2A,\qquad d\ge2A.
$$

相加得 $d\ge D$，矛盾。这证明了固定曲线的断言。第 1 节已经将
$j\le K n^{5/6-\varepsilon}$ 的所有充分大解放在一条固定曲线上，定理得证。

## 4. 不均匀分组时的加强

沿任意满足 (1)、$n\to\infty$ 的序列取子列，使以下六个因子和 $j$
相对于 $n$ 的对数都收敛。记

$$
 U_{00}=\gcd(n,j),\qquad w_{tr}=\lim\log_n U_{tr},\qquad
 \alpha=\lim\log_n j,\qquad H=\sum_{t=0}^2\sum_{r=0}^t w_{tr}^2 .
$$

这样的子列存在，因为所有对数都在 $[0,1]$ 内。对每组极限都有

$$
 \boxed{\quad
 \alpha\ge\min(1,H),\qquad
 H=\frac56+w_{00}^2+
 \sum_{r=0}^1(w_{1r}-1/2)^2+\sum_{r=0}^2(w_{2r}-1/3)^2 .
 \quad}                                                           \tag{5}
$$

第二个等式由 (2) 得到，因为两行的权重之和分别为 1。

若 $\alpha<\min(1,H)$，取 $\alpha<\beta<\min(1,H)$ 和
$\sqrt{\beta H}<R<H$。在六个点 $(t,r)$ 分别指定重数
$k_{tr}=\lfloor Lw_{tr}\rfloor$，采用 $a+\beta b<LR$ 的单项式。
未知数和齐次约束数的二次项分别为 $L^2R^2/(2\beta)$ 与 $L^2H/2$，
故充分大的固定 $L$ 给出非零整数多项式。新增的 $U_{00}$ 与另外五个
因子均互素，因为 $m_2$ 为奇数且 $2m_2=n-2$。
因此多项式值被 $\prod U_{tr}^{k_{tr}}$ 整除，且

$$
 \lim\log_n\left(\prod U_{tr}^{k_{tr}}\right)
     =\sum k_{tr}w_{tr}\ge LH-\sum w_{tr}>LR
$$

对充分大的 $L$ 成立。沿子列最终有 $j\le n^\beta$，多项式的绝对值
为 $o(n^{LR})$，只好恒为零。由于 $\beta<1$，这和第 2、3 节矛盾。

特别地，若存在 $\log_n j\to5/6$ 的坏对序列，则必有
$\gcd(n,j)=n^{o(1)}$，两个 $U_{1r}$ 各为 $n^{1/2+o(1)}$，
三个 $U_{2r}$ 各为 $n^{1/3+o(1)}$。这是因为每个收敛子列的极限
都已由 (5) 唯一确定。又由坏对的低位条件，$n$ 的奇数部分 $u$
整除 $3j$，所以 $u\le3\gcd(n,j)=n^{o(1)}$。

## 5. 任意固定多项式与代数斜率

先说明这里引用的已知结论。
[Plasma AI 的固定曲线定理，第 3 节](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_curves)
适用于 $4\le j<n/2$ 且下列三个数的分母只涉及固定有限素数集的整数对。

$$
 \frac{j}{n},\qquad \frac{3j(j-1)}{n-1},\qquad
 \frac{j(j-1)(j-2)}{(n-1)(n-2)} .
$$

它断言任意固定的非零有理多项式的零点集中只有有限多个这样的整数对。
对于坏对，[初始整除条件](../Erdos699/CubicEdge.lean) 给出严格的 $2j<n$
和后两个数的整性。又因为 $u\mid3j$，第一个数只可能有分母素数 2 和 3。
故定理适用。下节给出针对坏对的另一种收尾论证。

设 $F$ 如多项式定理。选定
$\max(0,5r/6-\varepsilon)<\gamma<5r/6$。
在第 1 节保留五个点和原来的重数，改用以下多项式作为未知系数的基。

$$
              X^a Y^b F(X,Y)^c,\qquad
              a,c\ge0,\quad 0\le b<r,\quad a+b+\gamma c<5L .
$$

它们在 $\mathbf Q$ 上线性无关。确实，按 $(b,c)$ 合并后，非零组的
$Y$ 次数分别为 $b+rc$，两两不同。其最高次系数是一个非零的 $X$
多项式乘以 $F$ 关于 $Y$ 的首项系数的 $c$ 次幂，故不会消失。
对每个 $b$ 单独计数，这组基的大小为

$$
                   \frac{25r}{2\gamma}L^2+O_{F,\gamma}(L).
$$

主项系数大于 15，存在一个满足重数要求的非零整系数线性组合。
若 $|F(n,j)|\le K n^{5r/6-\varepsilon}$，则最终 $|F(n,j)|\le n^\gamma$。
又 $j\le n$，故这个组合在 $(n,j)$ 的值为 $o(n^{5L})$。
由第 1 节的整除性，其值最终只能为零。固定曲线定理给出所求的有限性。

对实代数数 $\theta$，取其整系数最小多项式 $f_0$ 的齐次化
$F(X,Y)=X^r f_0(Y/X)$。由 $f_0(\theta)=0$ 及中值定理，在 $0\le j/n\le1/2$
时有 $|F(n,j)|\le C_\theta n^r |j/n-\theta|$，于是得到所述的斜率结论。

同样的基可用于第 4 节的六点插值。若沿一列坏对 $n\to\infty$，所有权重
和 $\delta=\lim \log_n |F(n,j)|$ 都存在，则

$$
                            \delta\ge r H.                           \tag{6}
$$

有限多个 $F(n,j)=0$ 的点可预先删去。若 $\delta<r H$，取
$\delta<\gamma<rH$ 及 $\sqrt{\gamma H/r}<R<H$。对
$a+b+\gamma c<LR$ 的上述基，未知数二次项为 $rL^2R^2/(2\gamma)$，
严格大于六点约束的 $L^2H/2$。第 4 节的同一整除估计迫使一个固定非零
多项式最终消失，与已知定理矛盾。取 $F=Y$ 即得所有坏对极限满足
$5/6\le H\le1$，且 (5) 中的截断可去掉。

## 6. 已知固定曲线定理在坏对上的一个验证

本节验证第 5 节所需的特例。几何约化和多项式 abc 的路线见上述
[Plasma AI 证明第 2、3 节](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_curves)。
下面在估计互异根数时保留一个公因子，从而可以直接用二次多项式的单根结束论证。
所用三项式也可参照 [zpx320 的算术引理](https://github.com/zpx320/erdos-699/blob/fcc5e1a9ce9307a59f6701a2963b192e9bd5255b/paper/main.tex#L26-L43)。

假设一条固定曲线含无穷多个坏对。沿用第 2 节的模型与 (3)，这次只要求
$n\to\infty$。那里用 Runge 定理得到的单轨道结论仍然成立。由 $j/n\le1/2$
和局部极阶比较，$y/x$ 在这个轨道上正则。它不可能为常数，若
$y=\kappa x$，则 $0<\kappa\le1/2$，函数 $f$ 会在 $x=1$ 处有极点。
故 $y/x$ 另有至少一个极点。

沿序列有 $3y/x\in\mathbf Z[1/2]$。将这个函数加入 (3)，取五个函数的
仿射图像。依 [Siegel 的整点定理](https://annals.math.princeton.edu/2004/160-2/p09)，
光滑射影模型的亏格为零，这些函数至多有两个不同的几何极点。
这里图像和原曲线双有理，因为保留了坐标 $x,y$。因此 (3) 的极点和
$y/x$ 的极点各只有一个。二者分别在 $\mathbf Q$ 上有定义。这个亏格零模型
有有理点，故可选 $\mathbf P^1$ 的参数 $T$，将前者放在无穷远，后者放在零点。
于是 $x,y,f,g\in\mathbf Q[T]$，且 $y/x$ 约分后的分母是常数乘以 $T$ 的正次幂。

在 $\mathbf Q[T]$ 中写

$$
 s=\gcd(x,y),\quad x=sN,\quad y=sh,\quad
 L=x-1,\quad V=x-2,\quad N=cT^k\ (c\ne0,\ k\ge1).
$$

记 $D=\deg x,\ d=\deg y,\ e=\deg s$，则 $0<d\le D$ 且
$\deg(x-y)=D$，后者由 $x/2\le x-y<x$ 沿序列成立得到。定义

$$
        m=\frac{h(N-h)}{L},\qquad
        w=\frac{m(N-2h)}{V},\qquad z=\frac{m^2(s^2 m-1)}{V^2}.
$$

这三个量均为非零多项式。先由 $L\mid y(y-1)$ 及 $\gcd(s,L)=1$
得 $L\mid h(N-h)$。对 $V$ 的任一不可约因子的完整幂 $Q$，由
$V\mid y(y-1)(y-2)$ 可知 $y$ 模 $Q$ 取值 $0,1,2$ 之一。
若为 0 或 2，则 $Q\mid m$。若为 1，则 $Q\mid N-2h$，且

$$
                s^2m-1=(y-1)(x-y-1)/L
$$

被 $Q^2$ 整除。这证明了整性。坏对满足 $4\le j<n/2$，故各分子不恒为零。

直接展开得到

$$
                  m^3=w^2+zN^2,\qquad
                  \deg m=d-2e,\quad \deg w\le d-3e.                 \tag{7}
$$

事实上，等式乘以 $V^2/m^2$ 后，右端化为
$m x^2-4h(N-h)=mV^2$。设 $G=\gcd(m^3,w^2)$，因 $\gcd(m,N)=1$
而有 $G\mid z$。再记 $A=m/\gcd(m,V)$，则由 $Vw=m(N-2h)$
知 $A$ 同时整除 $m,w$。

对 (7) 除以 $G$ 后应用
[Mason–Stothers 多项式 abc 定理](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/FLT/MasonStothers.lean)。
三项两两互素且非零，最后一项 $N^2z/G$ 在 $T=0$ 有零点，故非常数。
三项所有不同的根都来自 $m,w,z/G$ 和 $T$。其中 $m,w$ 的互异根总数
至多为 $\deg m+\deg w-\deg A$，因为它们都整除 $mw/A$。
定理中减去的 1 抵消 $T=0$ 这一根的贡献，故

$$
 2(D-e)+\deg(z/G)\le\deg m+\deg w-\deg A+\deg(z/G).
$$

消去同项后，$2(D-d)+3e+\deg A\le0$。各项非负，只能有
$D=d,\ e=\deg A=0$。于是 $x$ 是 $T$ 的单项式，且 $m\mid V$
与 $\deg m=\deg V$ 同时成立。因此存在常数 $b$ 使
$y(x-y)=b(x-1)(x-2)$，沿坏对求值可知 $b>0$。

最后

$$
                  (x-2y)^2=(1-4b)x^2+12bx-8b .
$$

作为 $x$ 的多项式，右边有一个非零单根。若二次项存在，其判别式为
$16b(b+2)>0$，否则它是非恒定一次式。代入非常数单项式 $x=c' T^k$
后，非零单根仍给出单根，和左边为平方矛盾。这就验证了所引用的特例。

## 7. 代数斜率的指数可与次数无关

固定实代数数 $\theta$ 和 $8/47<\delta<1$。只需排除一列
$n\to\infty$ 且 $|j/n-\theta|\le n^{-\delta}$ 的坏对。本文开头所述
常数 $K$ 可通过稍微减小指数吸收。

设 $n=2^h u$ 且 $u$ 为奇数，令 $U=u/\gcd(u,3)$。
由 $u\mid3j$ 得 $U\mid n,j$。取子列使
$\eta=\lim\log_n U$ 存在，则 $0\le\eta\le1$ 且
$\lim\log_n 2^h=1-\eta$。

### 7.1 同一个整数向量

取充分大的偶数 $L$，令 $k=L/2$。在总次数不超过 $6L$ 的有理系数
多项式中，令 $V$ 由下述零点重数条件定义。

$$
 (0,0): k,\qquad (1,r):3L\ (r=0,1),\qquad (2,r):2L\ (r=0,1,2).
$$

设 $M=\dim V,\ x=M/(3L^2)$。按约束数有

$$
 M\ge\binom{6L+2}{2}-2\binom{3L+1}{2}-3\binom{2L+1}{2}
                         -\binom{k+1}{2}
   =\frac{23}{8}L^2+O(L),
 \qquad x\ge\frac{23}{24}+O(1/L).
$$

还由总次数上界知 $M=O(L^2)$。选一组整系数的有理基 $B_1,\ldots,B_M$。
由第 1 节的整除论证，利用 $U,m_1,m_2$ 都是两两互素的奇数，可知

$$
 \Delta=U^k m_1^{3L}m_2^{2L},\qquad
 \mathbf v=\frac{(B_1(n,j),\ldots,B_M(n,j))}{\Delta}\in\mathbf Z^M.
$$

若 $\mathbf v=0$，由固定曲线定理，$B_1(n,j)=0$ 仅可能发生有限多次。
以下只需考虑 $\mathbf v\ne0$，且 $\|\mathbf v\|_\infty\ll_L n^{6L}$。
对固定的 $L$，有 $\lim\log_n\Delta=(5+\eta/2)L$。

### 7.2 无穷位的基

将 $V$ 的系数域扩张到 $\mathbf Q(\theta)$，用
$X^a(Y-\theta X)^b$ 表示各元素，赋予该单项式权重 $a+(1-\delta)b$。
按权重从大到小排列，平局任取固定顺序。行消元给出一组基 $P_i$，
其首项各不相同，且每个基元素的首项权重都不小于其余各项。
若首项为 $(a_i,b_i)$，令

$$
             t_i=6L-a_i-b_i+\delta b_i .
$$

于是 $|P_i(n,j)|\ll_{L,\theta,\delta} n^{6L-t_i}$。
满足 $t_i\le T$ 的首项至多有 $T^2/(2\delta)+O_\delta(T+1)$ 个，
因为非负整数对 $(6L-a_i-b_i,b_i)$ 必须落在 $v+\delta b\le T$ 内。
把 $M-\#\{i:t_i\le T\}$ 从 0 积分到 $\sqrt{2\delta M}$，便得到

$$
 \sum_i t_i\ge \frac23 M\sqrt{2\delta M}-O_\delta(M),
 \qquad
 \frac{\sum_i t_i}{LM}\ge\frac23\sqrt{6\delta x}-O_\delta(1/L).    \tag{8}
$$

### 7.3 素数 2 处的基

按 $V_a=\{B\in V:X^a\mid B\}$ 的下降过滤选一组相容的有理基 $Q_i$。
即从最小的非零子空间起逐级扩充基。各基元素可乘常数使系数为整数。
设 $b'_i$ 为 $Q_i$ 所含因子 $X$ 的重数，则

$$
       |Q_i(n,j)|_2\le 2^{-h b'_i},\qquad
       \sum_i b'_i=\sum_{a=1}^{6L}\dim V_a .
$$

对 $1\le a\le L$，可在 $V_a$ 中取形如
$X^a(X-1)^{3a}(X-2)^{2a}R(X,Y)$ 的多项式。
这里 $R$ 的次数上界为 $6(L-a)$，在 $X=1,2$ 的两行分别要求
$3(L-a),2(L-a)$ 的重数，在原点要求 $(k-a)_+=\max(k-a,0)$ 的重数。
因此

$$
 \dim V_a\ge 3(L-a)^2+3(L-a)+1-\binom{(k-a)_++1}{2}.
$$

相加给出

$$
 \sum_i b'_i\ge L^3-\frac{k^3}{6}-O(L^2)
               =\frac{47}{48}L^3-O(L^2),\qquad
 \frac{\sum_i b'_i}{LM}\ge\frac{47}{144x}-O(1/L).                  \tag{9}
$$

### 7.4 应用子空间定理

以 $B_i$ 为坐标，$P_i$ 和 $Q_i$ 分别给出两组线性无关的线性形式
$\ell_{i,\infty},\ell_{i,2}$。无穷位的系数是代数数，素数 2 处的系数是有理数。
取值为 $P_i(n,j)/\Delta$ 与 $Q_i(n,j)/\Delta$。由于 $\Delta$ 为奇数，
$|\Delta|_2=1$。设

$$
             W=\prod_{i=1}^M|\ell_{i,\infty}(\mathbf v)|
                                      |\ell_{i,2}(\mathbf v)|_2 .
$$

先固定 $L$ 再让 $n$ 沿子列趋于无穷。若某一因子为零，子空间定理的乘积不等式自动成立。
其余情况由 (8)、(9) 得

$$
 \limsup\frac{\log_n W}{LM}
 \le 1-\frac\eta2-\frac23\sqrt{6\delta x}
               -(1-\eta)\frac{47}{144x}+O_\delta(1/L).            \tag{10}
$$

去掉误差项的右边对 $\eta$ 为仿射函数。取 $\eta=0$，由算术几何平均不等式

$$
             \frac23\sqrt{6\delta x}+\frac{47}{144x}
                   \ge (47\delta/8)^{1/3}>1 .
$$

取 $\eta=1$，由 $x\ge23/24+O(1/L)$ 和 $\delta>8/47$ 得
$\tfrac23\sqrt{6\delta x}>1/2$，且留有固定正余量。因此可先选定足够大的
$L$，使 (10) 右边严格为负，故对某个 $\rho>0$ 最终有
$W\le \|\mathbf v\|_\infty^{-\rho}$。

按 [Schlickewei 的子空间定理，Bilu 综述定理 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)，
取地方集 $\{\infty,2\}$，这些非零整数向量落在有限多个真有理线性子空间里。
每个子空间给出 $B_i(n,j)$ 之间一个非平凡的固定有理线性关系。
因 $B_i$ 线性无关，该关系对应非零多项式。故所有这些坏对落在有限多条
固定曲线上，与第 5 节所引的固定曲线定理矛盾。这就证明了统一指数。

**奇数部分较小的序列**　若 $u=n^{o(1)}$，则 $\eta=0$。此时可在
上面的证明中选 $k=0$，并从任意 $1/6<\delta<1$ 出发。
去掉原点的重数条件后，(9) 的分子下界变为
$\sum_i b'_i\ge L^3-O(L^2)$。故 (10) 中除误差外的上界变为

$$
                  1-\frac23\sqrt{6\delta x}-\frac1{3x}
                    \le 1-(6\delta)^{1/3}<0 .
$$

其余步骤不变。这排除了在这种序列中以 $n^{-1/6-\varepsilon}$ 或更小
的误差逼近给定实代数数的可能性。

## 外部结果与可核查来源

- [Levin, *Variations on a theme of Runge*, 定理 2](https://arxiv.org/pdf/0805.1345#page=2)
  提供第 2 节使用的整点有限性判据。将多个整值函数组合起来的做法也可比较
  [针对第 699 题较大下标的 Runge 判据](https://erdosproblems.ai/wiki/research/erdos_699/methods/details/runge_curve_criterion)。
- [Stacks Project，曲线与函数域](https://stacks.math.columbia.edu/tag/0BXX)
  给出光滑射影模型所需的基本事实。[曲线上的次数](https://stacks.math.columbia.edu/tag/0AYQ)
  说明次数与除子重数的关系。第 3 节也可直接使用紧黎曼曲面上非常数亚纯函数的
  每个纤维按重数计具有相同大小这一经典事实。
- 低位条件的直接来源为 [Lee 的第三阶证明及其本项目适配版](../Erdos699/LeeI3.lean)
  与 [CubicEdge.lean](../Erdos699/CubicEdge.lean)。按余数分组的相关工作见
  [Plasma AI 的第三阶研究](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups)。
  整点论证不依赖有限搜索。第 6 节的多项式 abc 定理在特征零上已有证明，
  全文不需要整数 abc 猜想。
