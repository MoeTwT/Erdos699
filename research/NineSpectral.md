# 第 9、14 列的谱高度上界

**证明状态**　以下无穷段论证依赖 OpenAI 预印本的谱高度不等式，尚未由 Lean 或独立同行核实。有限段 $n<2^{8192}$ 已由 [NineColumns.lean](../Erdos699/NineColumns.lean) 中的 `Erdos699.nine_fourteen_initial` 验证。两段合用，在接受下述外部结果的前提下，可得第 9、14 列的全范围结论。本文不改变 Lean 中尚待解决的列。

设 $i\in\{9,14\}$，$i<j\le n/2$。要证明存在素数 $p\ge i$ 同时整除 $\binom ni$ 与 $\binom nj$。这两列的 $i$ 都是合数，所以也有 $p>i$。

这里沿用 [第 8 列的高阶单区间方法](IndexEight.md)，将阶数降至 100，改用区间 $[1,6/5)$，并将实度量的中心移至 4。外部输入为 OpenAI，[Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/b114a055eff859a44125453ac48797b1e16702db/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)，2026 年 12 月 14 日版，印刷页 7–11 的定理 2.1、引理 2.2 及相关定义。下文核算应用条件和常数，未复核该预印本对定理本身的完整证明。

## 1. 小素数幂的下界

反设没有这样的素数。令 $S=\{p:p<i,\ p\text{ 为素数}\}$。对 $p\in S$ 取使 $m_p=v_p(n-t_p)$ 最大的位置 $0\le t_p<i$，允许不同的素数选择同一个位置。置

$$
W=\prod_{p\in S}p^{m_p},\qquad
V=\prod_{p\ge i,\ p\ \mathrm{prime}}p^{v_p(\binom ni)}.
$$

Legendre 公式中每一层进位的贡献至多为 1，且第 $a$ 层进位要求 $n-i+1,\ldots,n$ 中至少有一项被 $p^a$ 整除。因此 $\binom ni\le WV$。

当 $i=9,14$ 时分别取 $k=6,9$，并记 $m=3k-i+1$。沿用 van Doorn 与 Rocca 的三角乘积，令

$$
F=\prod_{a=0}^{k-1}[(j-a)(n-j-a)(n-i+1+a)]^{k-a}.
$$

若 $p^e\parallel V$，则 $p>i$，恰有一个 $0\le t<i$ 满足 $p^e\mid n-t$。反例条件给出 $p\nmid\binom nj$，故 $s=j\bmod p^e\le t$ 且 $(n-j)\bmod p^e=t-s$。上式中 $p^e$ 的重数至少为

$$
(k-s)_++(k-t+s)_++(k-i+1+t)_+\ge m.
$$

于是 $V^m\le F\le n^{3k(k+1)/2}$。结合 $\binom ni\ge (n/i)^i$，得到

$$
W\ge i^{-i} n^{\delta_i},\qquad
\delta_i=i-\frac{3k(k+1)}{2m},\qquad
\delta_9=\frac{27}{10},\quad \delta_{14}=\frac{61}{14}.                    \tag{1}
$$

## 2. 实度量和稳定性

以下 $\log$ 为自然对数。设 $n\ge2^{8192}$，则 $H=\log n>5400$。取

$$
T=6/5,\quad I=[1,T),\quad \ell=\int_I\frac{du}{u^2}=1/6,\quad b=100,
\quad x_p=(m_p-b+1)_+\log p,\quad X=\sum_{p\in S}x_p.
$$

由 (1) 和 $\log14<3,\ \log210<6,\ \log30030<11$ 得

$$
\begin{aligned}
i=9:\quad X&\ge\log W-99\log210>\tfrac{27}{10}H-621>\tfrac{129}{50}H,\\
i=14:\quad X&\ge\log W-99\log30030>\tfrac{61}{14}H-1131>4H.
\end{aligned}                                                        \tag{2}
$$

在定理 2.1 中取 $E=\mathbf Q$，在 $I$ 内以阶数 $b$ 测试固定点 $P=[1:n]$，其他频率不作测试。在 $p\in S$ 处选旗基 $\alpha_p=(1,t_p)$、$\beta_p=(0,1)$，令旗权重为 $w_p=x_p/T$。其他有限处用标准基，权重为零。在无穷处取

$$
L=\begin{pmatrix}2&-2\\0&1/2\end{pmatrix}\in\mathrm{SL}_2(\mathbf R),\qquad
h([1:y])=\tfrac12\log\bigl(4+(y-4)^2/4\bigr)\quad(y\in\mathbf Z).
$$

因此 $h(P)\le H$。第 9 列的旗高度至多 $\frac12\log 8<11/10$，第 14 列的旗高度至多 $\frac12\log(97/4)<2$。由于同一位置的选中幂之积整除 $n-t$，每条旗线的质量至多为 $H/T$，由 (2) 严格小于旗总质量 $X/T$ 的一半。测试点异于所有旗，其质量 $b\ell$ 小于旗总质量，因此稳定性成立。

## 3. 单槽与谱高度估计

由于 $T<2\le p$，每个频率轨道至多有一个活跃槽，标量接触项为零。[第 8 列笔记第 2 节](IndexEight.md) 的高阶局部计算只用到 $1<T<2$、阶数 $b$ 为正整数、旗基为 $(1,t_p),(0,1)$ 且 $u w_p\le (m_p-b+1)_+\log p$，故原样适用。具体地，对 $m_p\ge b$，在 $A_{\inf}/(\xi^b)$ 中展开

$$
p^{m_p}=(\langle p\rangle+\xi)^{m_p}
\in\langle p\rangle^{m_p-b+1} A_{\inf}\pmod{\xi^b}.
$$

这使测试行在移位输入格上的像恰为赋值 $u w_p/2$ 的 Teichmüller 元生成的格在商环中的像。若 $m_p<b$，则 $w_p=0$，结论直接成立。逐层取核时使用 $A_{\inf}\cap\xi^j A_{\inf}[1/p]=\xi^j A_{\inf}$，故各层枢轴均等于 $u w_p/2$。先对有理赋值移位计算，再用预印本引理 2.2 延拓至实移位。因而

$$
G_p=\frac{b w_p}{2}\log T.
$$

这里只有一个区间，且测试点有理，所以反射项 $D_P\le0$。原文 (2.3) 给出

$$
C_P=\tfrac12 b^2\ell\,[\mathcal H(T)-\Gamma_0],\qquad
\mathcal H(6/5)=6\log(6/5)+\log5<4,\qquad \Gamma_0>0.
$$

代入定理 2.1 得

$$
\sum_{p\in S}w_p(50\log T-h([\alpha_p]))
<\frac{100}{6}(H+100).                                                 \tag{3}
$$

另一方面，$\log(6/5)>2/11$，由 (2) 得 (3) 左端分别严格大于

$$
\begin{aligned}
i=9:\quad &\tfrac56(100/11-11/10)\tfrac{129}{50}H>17H,\\
i=14:\quad &\tfrac56(100/11-2)4H>17H.
\end{aligned}
$$

但 $H>5400>5000$ 时 $17H>100(H+100)/6$，矛盾。因此反例必须满足 $n<2^{8192}$，而这一范围已由[有限段的 Lean 证明](NineMethod.md)排除。

上述对数界只需初等不等式。对 $z>1$ 有 $\log z>2(z-1)/(z+1)$，分别代入 $2$ 和 $6/5$。由 $e>8/3$ 可验 $\log14<3$、$\log210<6$、$\log30030<11$、$\log5<2$ 及 $\log(97/4)<4$。由 $e^{7/10}>1+7/10+(7/10)^2/2+(7/10)^3/6>2$，得 $\log2<7/10$。
