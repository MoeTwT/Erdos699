# 第 7 列的三个二次因子与谱高度验证

**证明状态**　[Plasma 已公布第 7 列的计算辅助证明](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/index_7_complete)。本笔记给出另一条较短的路线，依赖 OpenAI 的谱高度预印本。第 1 节关于三个二次因子的比较现已有[独立 Lean 证明](../Erdos699/SevenConics.lean)，另见[不使用谱高度的第七列归约](SevenMethod.md)。谱高度部分仍未由 Lean 或独立同行核实。有限部分用独立的整数程序完整执行。本文不改变 Lean 中尚待解决的列。

**结论**　在接受下述谱高度定理的前提下，若 $7<j\le n/2$，则存在素数 $p\ge7$ 同时整除 $\binom n7$ 与 $\binom nj$。这里允许 $p=7$。

证明的关键是将三个二次因子加入 van Doorn 与 Rocca 的三角乘积方法，得到指数 $23/11>2$。再用[第 8 列笔记](IndexEight.md)的单区间计算给出 $n<2^{2\,000\,000}$，最后用中国剩余定理排除有限区间。外部分析输入为 OpenAI，[Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/b114a055eff859a44125453ac48797b1e16702db/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)，2026 年 12 月 14 日版，印刷页 7–11 的定理 2.1、引理 2.2 及相关定义。本文没有复核该预印本对定理本身的完整证明。

## 1. 整数界

反设没有这样的素数。设 $x=j$，$y=n-j$，故 $x,y\ge8$。记 $S=\{2,3,5\}$，令 $V$ 是 $\binom n7$ 除去所有 $S$ 中素因子后的整数。对 $p\in S$ 选取使 $m_p=v_p(n-t_p)$ 最大的位置 $0\le t_p\le6$，置 $W=\prod_{p\in S}p^{m_p}$。Legendre 公式中每个进位层贡献至多为 1，且第 $a$ 层进位要求区间内有一项被 $p^a$ 整除。故 $\binom n7\le WV$。同时，由

$$
\binom nj\binom j7=\binom n7\binom{n-7}{j-7}
$$

及 $\gcd(V,\binom nj)=1$，得 $V\mid\binom j7$。

定义

$$
\begin{aligned}
Q(x,y)&=2x^2+xy+2y^2-10x-10y+12,\\
R(x,y)&=2x^2+3xy+3y^2-14x-18y+24,\\
a&=(12,10,8,4,0,0,0),\qquad d=(0,0,0,4,8,10,12),\\
F&=Q(x,y)R(x,y)R(y,x)\prod_{h=0}^6[(x-h)(y-h)]^{a_h}(n-h)^{d_h}.
\end{aligned}
$$

若 $p^e\parallel V$，则 $p\ge7$，有唯一的 $0\le t\le6$ 使 $p^e\mid n-t$。当 $p=7$ 时，分母 $7!$ 恰好去掉一层，故此时甚至有 $7^{e+1}\mid n-t$。反例条件给出 $p\nmid\binom nj$，故由 Lucas 定理，$s=x\bmod p^e\le t$，且 $y\bmod p^e=t-s$。

因此，$p^e$ 在 $F$ 中的重数至少为

$$
a_s+a_{t-s}+d_t+[Q(s,t-s)=0]+[R(s,t-s)=0]+[R(t-s,s)=0].
$$

对 $0\le s\le t\le6$ 的 28 个点逐一代入，此数至少为 22。三个二次因子在 $x,y\ge8$ 时均为正，且依次至多为 $2n^2,3n^2,3n^2$。结合 $(x-h)(y-h)\le n^2/4$ 得

$$
2^{68}V^{22}\le 2^{68}F\le18 n^{108}.                                  \tag{1}
$$

当 $n\ge256$ 时，$\binom n7\ge (250/256)^7n^7/5040>n^7/2^{13}$。由 $V\le n^{108/22}$ 得

$$
                     W> 2^{-13} n^{23/11}.                              \tag{2}
$$

## 2. 谱高度上界

以下 $\log$ 为自然对数。设 $n\ge2^{2\,000\,000}$，则 $H=\log n>4\,000\,000/3$。令

$$
T=26/25,\qquad I=[1,T),\qquad \ell=\int_I\frac{du}{u^2}=1/26,\qquad b=5000,
$$

并置 $x_p=(m_p-b+1)_+\log p$，$X=\sum_{p\in S}x_p$，$w_p=x_p/T$。由 (2) 及 $\log 2<1,\log30<4$，

$$
 X\ge\log W-4999\log30>\frac{23}{11}H-20010>2H.                         \tag{3}
$$

在定理 2.1 中取 $E=\mathbf Q$，在 $I$ 内以阶数 $b$ 测试固定点 $P=[1:n]$，其余频率不作测试。对 $p\in S$，以 $(1,t_p),(0,1)$ 为旗基，权重取 $w_p$。其他有限处用标准基和零权重。实度量来自右乘矩阵

$$
 L=\begin{pmatrix}2&-3/2\\0&1/2\end{pmatrix},\qquad
 h([1:z])=\tfrac12\log(4+(z-3)^2/4)\quad(z\in\mathbf Z).
$$

因此 $h(P)\le H$，每条旗的高度至多 $\log(5/2)<1$。同一位置的选中幂之积整除 $n-t$，所以每条旗线的质量至多为 $H/T$，由 (3) 严格小于旗总质量 $X/T$ 的一半。点 $P$ 异于各旗且其质量 $b\ell$ 小于旗总质量，所以稳定性成立。

因 $1<T<2\le p$，每个频率轨道至多有一个活跃槽，标量接触项为零。[第 8 列笔记第 2 节](IndexEight.md) 的局部计算对任意正整数阶数以及 $1<T<2$ 都适用。在 $A_{\inf}/(\xi^b)$ 内展开 $p^{m_p}=(\langle p\rangle+\xi)^{m_p}$ 后，每一项都含有 $\langle p\rangle^{(m_p-b+1)_+}$。因此对 $u\in I$，由 $u w_p\le x_p$，每层枢轴均等于 $u w_p/2$。从而 $G_p=(b w_p/2)\log T$。

只有一个区间且标记点有理，故 $D_P\le0$。又有

$$
 C_P=\tfrac12 b^2\ell\,[\mathcal H(T)-\Gamma_0],\qquad
 \mathcal H(T)=26\log(26/25)+\log25<6,\qquad \Gamma_0>0.
$$

由定理 2.1 除以 $b\ell$ 得

$$
 \frac{\tfrac12\log T-1/b}{T-1}X < H+\tfrac32 b.
$$

但 $\log T>2(T-1)/(T+1)=2/51$，故左端严格大于

$$
 \frac{4949}{10200}\left(\frac{23}{11}H-20010\right)>H+7500.
$$

最后一个不等式在 $H=4\,000\,000/3$ 时已有正余量，且左端关于 $H$ 的斜率大于 1。这给出矛盾。以上对数界仅用到 $e>8/3$、$\log z<z-1$ 和 $\log z>2(z-1)/(z+1)$，后两式均取 $z>1$。

## 3. 有限验证

程序 [verify_seven_spectral.py](verify_seven_spectral.py) 同时检查第 1 节的 28 个点和上述有理常数。所有有限验证只使用整数。下文中的 $L,U$ 均为二进指数，区间取 $2^L\le n<2^U$。

**直接检查**　$16\le n<2^{16}$ 逐行计算 $V$，用 (1) 筛选。对留下的每行及其全部允许的列，检查 $V\mid\binom j7$，无符合者。

**中间区间**　从 $L=16$ 起令

$$
 U=\left\lfloor\frac{12(23L-143)}{154}\right\rfloor.
$$

由 (2)，$\log_2 W>(23L-143)/11\ge14U/12$。于是三个数 $12\log_2(p^{m_p})/U$ 的下取整之和至少为 12。可选非负整数 $h_p$，和为 12，使各 $p^{m_p}\ge 2^{h_pU/12}$。程序对所有这样的三元组，取不小于 $2^{h_pU/12}$ 的最小 $p$ 次幂作为模数。模数为 1 时略去，其他模数分别枚举 $0,\ldots,6$ 这七个余数。模数的乘积至少为 $2^U$，故每个同余类至多给出一行。对区间内的每一候选行进行与直接检查相同的筛选。令 $L\gets U$，直到 $L\ge300$。

**大区间**　设三个幂按大小为 $P\ge Q\ge R$。由 $P^3\ge W$、$Q^2\ge W/n$ 及 (2)，有 $P\ge2^u$、$Q\ge2^v$，其中

$$
 u=\left\lfloor\frac{23L-143}{33}\right\rfloor,\qquad
 v=\left\lfloor\frac{12L-143}{22}\right\rfloor,\qquad U=u+v-24.
$$

枚举 $P,Q$ 所属的六个有序素数对 $(p,q)$。取最小的 $p$ 次幂 $A\ge2^u$ 和最小的 $q$ 次幂 $B\ge2^v$。则 $n=a+Ak$，其中 $0\le a\le6$ 且 $0<k<2^{U-u}<B$。又有 $n\equiv c\pmod B$，$0\le c\le6$，因此

$$
 k\equiv(c-a)A^{-1}\pmod B.
$$

$c=a$ 已经不可能。程序核验模逆元，再检查 $d=1,\ldots,6$ 时 $\pm d A^{-1}$ 的最小非负剩余都不小于 $2^{U-u}$，排除全部可能。令 $L\gets U$，直到覆盖目标指数。

用 Python 3.9 或更新版本，在开启断言的情况下运行 `python3 verify_seven_spectral.py`。程序支持纯 Python 整数，建议安装 `gmpy2` 以加快最后几次大整数模逆运算。实测环境为 Python 3.14.5 和 gmpy2 2.3.2。输出如下。

```text
Small and medium ranges: 94195 rows, 802600 columns, 10 CRT bands up to 460 bits.
Large range: 41 CRT bands, 246 modular inverses, cutoff 2289798 bits.
```
