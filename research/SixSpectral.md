# 第 6 列的有限验证和三个余因子的乘积

**证明状态**　有限验证和下述下界不依赖谱高度预印本。乘积上界使用 OpenAI 的谱高度不等式。两部分都尚未形式化为 Lean。它们限制了剩余反例，没有解决第 6 列。

设 $6<j\le n/2$，且 $\binom n6,\binom nj$ 没有共同的素因子 $p\ge6$。令 $S=\{2,3,5\}$，对 $p\in S$ 取使 $m_p=v_p(n-t_p)$ 最大的位置 $0\le t_p\le5$，令

$$
P_p=p^{m_p},\qquad u_p=(n-t_p)/P_p,\qquad W=P_2P_3P_5.
$$

本文得到

$$
 n\ge 2^{16\,000\,000},\qquad 2^{-10}n^{9/5}<W<n^{1009/500}.             \tag{1}
$$

因而 $u_2u_3u_5>n^{981/1000}$。事实上 $\prod_p(n-t_p)>n^3/2$ 且 $n^{1/1000}>2$。这排除了 [Plasma 的六阶曲线障碍](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/index_6_curve_obstruction) 所举的中心轮廓 $u_2\le n^{.31},u_3\le n^{.36},u_5\le n^{.31}$，因为这些指数之和为 $.98$。这里没有排除完整的余因子范围。

## 1. 三个二次因子

取 $x=j,y=n-j$，所以 $x,y\ge7$。记 $V$ 为 $\binom n6$ 去掉 $2,3,5$ 的全部素因子后的整数。与[第 7 列](SevenSpectral.md)相同，Legendre 公式及二项式乘积恒等式给出 $\binom n6\le WV$，$V\mid\binom j6$。本列使用的多项式为

$$
\begin{aligned}
Q(x,y)&=x^2+y^2-3x-3y+2,\\
R(x,y)&=x^2+2xy+2y^2-7x-10y+12,\\
a&=(5,4,3,0,0,0),\qquad d=(0,0,0,3,4,5),\\
F&=Q(x,y)R(x,y)R(y,x)\prod_{h=0}^5 [(x-h)(y-h)]^{a_h}(n-h)^{d_h}.
\end{aligned}
$$

若 $p^e\parallel V$，则 $p\ge7$，且存在唯一的 $0\le t\le5$ 使 $p^e\mid n-t$。由 $p\nmid\binom nj$ 和 Lucas 定理，有 $s=x\bmod p^e\le t$ 及 $y\bmod p^e=t-s$。对全部 21 个点 $0\le s\le t\le5$，程序检验

$$
a_s+a_{t-s}+d_t+[Q(s,t-s)=0]+[R(s,t-s)=0]+[R(t-s,s)=0]\ge10.
$$

故 $V^{10}\mid F$。三个二次因子均为正，且分别至多为 $n^2,2n^2,2n^2$。于是

$$
                       2^{24} V^{10}\le4n^{42}.                        \tag{2}
$$

当 $n\ge256$，有 $\binom n6\ge (251/256)^6 n^6/720>2^{-10}n^6$，由此推出 $W>2^{-10}n^{9/5}$。

## 2. 有限检查

[整数验证器](verify_six_spectral.py)使用与[第 7 列](SevenSpectral.md)第 3 节相同的中国剩余定理方法。具体覆盖参数如下。

* $14\le n<2^{18}$ 逐行检验 (2)。对留下的每一行及全部允许的列检查 $V\mid\binom j6$，无符合者。
* 中间区间 $2^L\le n<2^U$ 从 $L=18$ 开始，取 $U=\lfloor12(9L-50)/70\rfloor$。由于 $\log_2 W>(9L-50)/5\ge14U/12$，整数 $\lfloor12\log_2 P_p/U\rfloor$ 的和至少为 12。枚举所有和为 12 的非负三元组 $h_p$，取不小于 $2^{h_pU/12}$ 的最小 $p$ 次幂为模数。枚举各非平凡模数下 $0,\ldots,5$ 的全部余数，模数乘积至少为 $2^U$，所以一个同余类至多给出一行。对候选行作同样的行列检验。每次令 $L\gets U$，直至 $L\ge460$。
* 大区间将三个素数幂排序为 $P\ge Q\ge R$。下表每行都保证 $P\ge2^u$、$Q\ge2^v$。第一行利用 $P^3\ge W$ 和 $Q^2\ge W/P$，第二行利用 $Q^2\ge W/n$。

| 条件 | $u$ | $v$ |
|---|---:|---:|
| $P<2^{11L/15}$ | $\lfloor(9L-50)/15\rfloor$ | $\lfloor(8L-150)/15\rfloor$ |
| $P\ge2^{11L/15}$ | $\lfloor11L/15\rfloor$ | $\lfloor(4L-50)/10\rfloor$ |

第一行的 $v$ 比直接计算的下界少 5，仍然有效。令 $U$ 为两行 $u+v$ 的较小值减 28。对每行和每个有序素数对 $(p,q)$，取最小的 $p$ 次幂 $A\ge2^u$ 及最小的 $q$ 次幂 $B\ge2^v$。若有反例则 $n=a+Ak$，$0\le a\le5$，$0<k<2^{U-u}<B$，且 $k\equiv(c-a)A^{-1}\pmod B$，其中 $0\le c\le5$。程序核验模逆元，并检查 $\pm dA^{-1}$ 对 $d=1,\ldots,5$ 的最小非负剩余全部至少为 $2^{U-u}$。零差也不可能，故排除了整个区间。每次令 $L\gets U$，直至覆盖式 (1) 的目标指数。

用 Python 3.9 或更新版本，在开启断言的情况下运行 `python3 verify_six_spectral.py`。支持纯 Python 整数，建议安装 `gmpy2` 以加快最后几次大整数模逆运算。实测环境为 Python 3.14.5 和 gmpy2 2.3.2。运行结果如下。

```text
Small and medium ranges: 296467 rows, 1591574 columns, 14 CRT bands up to 665 bits.
Large range: 86 CRT bands, 1032 modular inverses, cutoff 16472013 bits.
```

## 3. 把三个位置变为等高的旗

本节外部输入为 OpenAI，[Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/b114a055eff859a44125453ac48797b1e16702db/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)，2026 年 12 月 14 日版，印刷页 7–11 的定理 2.1、引理 2.2 和相关定义。本文未复核该预印本对定理本身的完整证明。

以下 $\log$ 为自然对数。设 $H=\log n>32\,000\,000/3$，反设 $W\ge n^{1009/500}$。若选中位置只有一至两个，同一位置的选中幂之积整除 $n-t$，故 $W\le n^2$，矛盾。因此 $r=t_2,s=t_3,t=t_5$ 两两不同。

构造整数对

$$
 U=(t-s)(n-r),\qquad V'=(t-r)(n-s),\qquad
 D=|(t-s)(t-r)(s-r)|\in[1,125].
$$

令 $g=\gcd(|U|,|V'|)$。由线性组合 $g\mid D$。取有理标记 $P=[U/g:V'/g]$。在 $2,3,5$ 处分别取旗 $[0:1],[1:0],[1:1]$。对应消失的坐标为 $U/g,V'/g,(V'-U)/g$，其中 $V'-U=(s-r)(n-t)$。故各旗的局部接近深度至少为 $m_p-v_p(D)$，以 $v_p(p)=1$ 为单位。具体地，在深度为正时，原始向量在该旗的一个整幺模基中写成 $(a,c)$，其中 $a$ 为 $p$ 进单位，$v_p(c)\ge m_p-v_p(D)$。于是局部坐标 $c/a$ 是同样深度的 $p$ 进有理整数。

取实度量矩阵 $L$，满足

$$
LL^{\mathsf T}=\frac2{\sqrt3}
\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix},\qquad \det L=1.
$$

三条旗的高度皆为 $S_0=\tfrac14\log(4/3)<73/1000$。因 $|U|,|V'|\le5n$，测试点满足 $h(P)\le H+\log10<H+3$。设

$$
 T=161/160,\qquad I=[1,T),\qquad \ell=1/161,\qquad b=8000,\qquad
 x_p=(m_p-v_p(D)-b+1)_+\log p,\qquad w_p=x_p/T.
$$

由 $\log30<7/2,\log125<5$，

$$
 X=\sum_{p\in S}x_p\ge\log W-\log D-7999\log30
       >\frac{1009}{500}H-28005>2H.                                     \tag{3}
$$

在定理 2.1 中取 $E=\mathbf Q$，频段 $I$ 上的阶固定为 $b$，其余频率不测试。上述三条旗分配相应权重，其余素数使用标准旗和零权重。每条旗的质量至多为 $H/T$，小于旗总质量的一半。点 $P$ 与三旗不同，质量 $b\ell$ 小于旗总质量，所以数据稳定。

[第 8 列笔记第 2 节](IndexEight.md)的局部证明仍然适用。唯一变化是有理坐标 $c/a$ 的分母可能不为 1，但它是 $p$ 进单位。其逆元属于 $\mathbf Z_p\subset A_{\inf}$，所以对 $m_p-v_p(D)\ge b$，模 $\xi^b$ 的展开仍含公因子 $\langle p\rangle^{m_p-v_p(D)-b+1}$。因此每层枢轴均为 $uw_p/2$。若权重为零，取本原有理行，由输入格的整性和至少一个单位坐标，枢轴全为零。由于 $T<2$，没有频率重叠，故 $G_p=(bw_p/2)\log T$。

只有一个区间且标记点有理，反射项非正，另有 $\mathcal H(T)=161\log(161/160)+\log160<7$。由谱高度不等式除以 $b\ell$ 得

$$
 \frac{\tfrac12\log T-73/(1000 b)}{T-1}X < H+3+\frac74 b.
$$

但 $\log T>2/321$，故左端由 (3) 严格大于

$$
 \frac{7976567}{16050000}\left(\frac{1009}{500}H-28005\right)>H+14003.
$$

最后一步在 $H=32\,000\,000/3$ 处已有正余量，且左端斜率大于 1。矛盾，证得 (1)。对数常数由 $e>8/3$、$\exp(.292)>1+.292+.292^2/2>4/3$ 和 $2(z-1)/(z+1)<\log z<z-1$（$z>1$）给出，程序用有理数核验相应的数值比较。
