# Erdős 第 699 题在第八阶的谱高度估计与有限验证

**证明状态**　下述第八阶结论依赖 OpenAI 预印本的定理 2.1，完整论证尚未经 Lean 或独立同行核实。第 1 节所需的整数界和整除关系现有[独立 Lean 证明](../Erdos699/Eighth.lean)，其中使用整个约分后的商和 $8G$。有限部分有单独的整数验证器，运行方法和输出见第 4 节。

**结论**　对所有整数 $8<j\le n/2$，存在素数 $p\ge8$ 同时整除
$\binom n8$ 与 $\binom nj$。由于 8 是合数，这里也得到严格门槛 $p>8$。

设反例为 $(n,j)$。第 1 节说明，四个小素数分别在 $n,n-1,\ldots,n-7$
中达到的最大幂，其乘积至少为 $n^{19/8}/512$（当 $n\ge256$）。
第 2 节对有理点 $[1:n]$ 用单一频率区间上的 400 阶谱高度不等式，推出
$n<2^{40000}$。第 3、4 节用中国剩余定理与整除检验排除此范围。
无需假设最大幂所在的位置互异。

外部分析输入是 OpenAI，[*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/b114a055eff859a44125453ac48797b1e16702db/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)，
2026 年 12 月 14 日，印刷页 7–11 的定理 2.1、引理 2.2 及其记号。本文没有复核该预印本对谱高度定理本身的整篇证明。
三角形乘积沿用 van Doorn 与 Rocca 的方法，相关的 Lean 证明见
[Triangle.lean](../Erdos699/Triangle.lean)。有限部分借鉴
[Foundation-0 的同余类筛选方法](https://github.com/Foundation-0/math0/tree/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/higher)。
下文自行给出并执行所需的全部有限验证，没有调用外部计算表或采用其公布的有限截止值。

## 1. 最大素数幂的乘积

记 $S=\{2,3,5,7\}$。令 $V$ 为从 $\binom n8$ 中除尽 $S$ 内所有素因子后的正整数。
置 $k=n-j$，并定义

$$
 F=\prod_{a=0}^4\big[(j-a)(k-a)(n-7+a)\big]^{5-a}.
$$

若 $p^e\parallel V$，则 $p\ge11$，存在唯一 $0\le t\le7$ 使 $p^e\mid n-t$。
反例条件给出 $p\nmid\binom nj$，故由 Legendre 公式在模 $p^e$ 的一项，
$s=j\bmod p^e\le n\bmod p^e=t$，且 $k\bmod p^e=t-s$。
于是 $F$ 中 $p^e$ 的重数至少为

$$
 (5-s)_+ +(5-t+s)_+ +(5-7+t)_+\ \ge\ 8,
 \qquad x_+=\max(0,x).
$$

因 $(j-a)(k-a)\le jk\le n^2/4$，有

$$
                     2^{30} V^8\le 2^{30}F\le n^{45}.                  \tag{1}
$$

另由 $\binom nj\binom j8=\binom n8\binom{n-8}{j-8}$ 及
$\gcd(V,\binom nj)=1$，可得

$$
                                  V\mid\binom j8.                      \tag{2}
$$


对 $p\in S$，取使 $m_p=v_p(n-t_p)$ 最大的 $0\le t_p\le7$，置
$W=\prod_{p\in S}p^{m_p}$。当 $t\ne t_p$ 时，
$v_p(n-t)\le v_p(t-t_p)$，所以去掉位置 $t_p$ 后各位置的赋值之和至多是
$v_p(t_p!(7-t_p)!)\le v_p(7!)$。
将此结论按素数相乘，注意到 $8!$ 的素因子都在 $S$，得到

$$
 (n-7)^8\le\prod_{t=0}^7(n-t)\le 7!\,W V.
$$

因此当 $n\ge256$ 时，由 (1) 得

$$
 W\ge \frac{2^{15/4}(249/256)^8}{7!}\,n^{19/8}
       > 2^{-9} n^{19/8}.                                               \tag{3}
$$

最后一步可由整数比较 $2^{51}249^{32}>5040^4\,256^{32}$ 检验。

## 2. 谱高度给出的行号上界

本节的 $\log$ 为自然对数。假设 $H=\log n\ge25000$。令

$$
 T=11/10,\quad I=[1,T),\quad \ell=\int_I\frac{du}{u^2}=1/11,\quad
 b=400,\quad x_p=(m_p-b+1)_+\log p,\quad X=\sum_{p\in S}x_p.
$$

由 (3)、$\log2<1$ 与 $\log210<6$，

$$
 X\ge\log W-399\log210>\frac{19}{8}H-2403>2H.                            \tag{4}
$$


### 高度和稳定性

在预印本定理 2.1 中取 $E=\mathbf Q$。只在 $I$ 上施加测试，
整个区间的阶均为 $b$，测试点恒为 $P=[1:n]$。实度量采用右乘矩阵

$$
 L=\begin{pmatrix}2&-7/4\\0&1/2\end{pmatrix}\in\mathrm{SL}_2(\mathbf R).
$$

在 $p\in S$ 处选整幺模基 $\alpha_p=(1,t_p),\ \beta_p=(0,1)$，
令旗 $[\alpha_p]$ 的权重为 $w_p=x_p/T$。其余有限处取标准基，权重为零。
对于 $[1:y]$ 且 $y\in\mathbf Z$，所有有限处的坐标最小赋值都是零，故

$$
 h([1:y])=\tfrac12\log\!\left(4+\tfrac{(2y-7)^2}{16}\right).
$$

所以 $h(P)\le H$，且 $h([\alpha_p])\le\log(\sqrt{113}/4)<1$。

测试点的质量为 $b\ell=400/11$，各旗的总质量为 $X/T$。
对任一位置 $t$，所有满足 $t_p=t$ 的 $p^{m_p}$ 之积整除 $n-t$，
所以该直线的质量至多 $H/T$。由 (4)，每条旗的质量都小于旗总质量的一半。
测试点与所有旗不同，其质量也小于旗总质量。故每条直线的质量至多是总质量的一半，
正好满足定理 2.1 的稳定性条件。

### 单槽的高阶局部计算

这里采用预印本第 2.1 节的赋值单位 $\nu_p(p)=\log p$。
因 $1<T<2\le p$，每个频率轨道至多有一个活跃槽，且该槽的编号是零。
原文 (2.2) 的标量接触项 $C_p^0$ 恒为零。

写 $A=A_{\rm inf}$，$\theta:A\to\mathcal O_{\mathbf C_p}$，
$\ker\theta=(\xi)$，其中 $\xi=p-\langle p\rangle$。
记 $B_r$ 为赋值 $r$ 的 Teichmüller 元或其倒数，亦即原文的 $T_r$。
先取使 $r=uw_p/2\in(\log p)\mathbf Q$ 的频率 $u$。
按原文 (2.1)，在旗基下输入两个坐标独立遍历 $B_r A$ 和 $B_{-r}A$。
测试行 $(1,n)=\alpha_p+(n-t_p)\beta_p$ 在
$A[1/p]/(\xi^b)$ 中的提升仍是同一有理行。

若 $m_p\ge b$，在 $A/(\xi^b)$ 中有

$$
 p^{m_p}=(\langle p\rangle+\xi)^{m_p}
          \in\langle p\rangle^{m_p-b+1}A\pmod{\xi^b},
$$

因为二项展开只剩下 $\xi$ 的次数小于 $b$ 的项。
由于 $2r=uw_p\le x_p=(m_p-b+1)\log p$，按 Teichmüller 元的整除关系，
$(n-t_p)B_{-r}A$ 的像包含于 $B_r A$ 的像。
若 $m_p<b$，则 $r=0$，同一包含关系由整性直接成立。
故测试输出在 $A[1/p]/(\xi^b)$ 中的像恰为 $B_r A$ 的像。
无权重的其他素数处也得到同样结论，取 $r=0$。

具体地，令输出为 $B_r a$，$a\in A$。
若前 $j$ 层读数为零，则 $a\in\xi^j A$。这是因为 $B_r$ 在该商环中是单位，
而 $A\cap\xi^j A[1/p]=\xi^j A$，后一个等式由
$A/(\xi)=\mathcal O_{\mathbf C_p}$ 无 $p$-挠逐次推出。
因此第 $j$ 层的非零读数赋值至少为 $r$，取 $a=\xi^j$ 即可达到。
所以每层枢轴都是 $uw_p/2$。由预印本引理 2.2 的连续性，此结论对所有实移位成立。
进而

$$
 G_p=D_p^0=\int_I b\,\frac{uw_p}{2}\frac{du}{u^2}
            =\frac{b w_p}2\log T.                                      \tag{5}
$$


### 应用谱高度定理

只有一个区间，且测试点有理，因此原文 (2.3)、(2.4) 给出

$$
 C_P=\tfrac12 b^2\ell\,[\mathcal H(T)-\Gamma_0],\qquad
 D_P\le0,\quad
 \mathcal H(T)=\frac{T\log T-(T-1)\log(T-1)}{T-1}
              =11\log(11/10)+\log10<4.
$$

这里 $\Gamma_0=\gamma+\log(2\pi)>0$。代入定理 2.1 及 (5)，得到

$$
 \sum_{p\in S}w_p\bigl(\tfrac b2\log T-h([\alpha_p])\bigr)
 \le b\ell h(P)+\tfrac12(C_P+D_P)< b\ell(H+b).
$$

除以 $b\ell$，利用 $T\ell=T-1$ 和 $\log(11/10)>1/10-1/200$，得

$$
 \frac9{20}X
 <\frac{\frac12\log T-1/b}{T-1}X
 < H+400.
$$

但 (4) 给出

$$
 \frac9{20}X-(H+400)>
       \frac{11}{160}H-\frac9{20}\,2403-400>0
       \qquad(H\ge25000).
$$

矛盾。因此 $\log n<25000$，由 $\log 2>2/3$ 可得 $n<2^{40000}$。

## 3. 有限区间的覆盖证明

验证器直接检查 $18\le n<2^{18}$。其余各带使用
$2^B\le n<2^U$，每次令下一带的 $B$ 等于当前的 $U$。
本节改用以 2 为底的对数，写 $a_p=\log_2(p^{m_p})$，故

$$
           0\le a_p<U,\qquad \sum_{p\in S}a_p> (19B-72)/8                 \tag{6}
$$

来自 (3)。若已知某些 $a_p\ge h_pU/d$，取 $q_p$ 为使
$q_p^d\ge2^{h_pU}$ 的最小 $p$ 幂，则 $q_p\mid n-t_p$。
只要选取的 $h_p$ 之和为 $d$，这些互素模数之积就至少为 $2^U$。
所以每组位置 $0\le t_p\le7$ 在本带至多留下一个 $n$，且它一定是
相应 CRT 类的最小非负代表元。

**四素数带**　当 $18\le B<45$，取 $U=\lfloor(19B-72)/14\rfloor>B$。
由 (6)，$\sum a_p>7U/4$，所以
$\sum_p\lfloor4a_p/U\rfloor>7-4=3$。
可选非负整数 $h_p\le\lfloor4a_p/U\rfloor$ 且 $\sum h_p=4$。
代码枚举所有这种总和为 4 的向量，忽略零坐标，取 $d=4$。

**两素数带**　当 $B\ge45$，取 $U=\lfloor(19B-72)/17\rfloor>B$。
将四个 $a_p$ 降序排列成 $a\ge b'\ge c\ge d'$，其和大于 $17U/8$。

* 若 $b'\ge U/2$，前两个素数的门槛可取 $(U/2,U/2)$。
* 若 $b'<U/2$，由 $a+3b'>17U/8$ 和 $a<U$ 分别得
  $a>5U/8$ 与 $b'>3U/8$，可取门槛 $(5U/8,3U/8)$。

第一种情况枚举无序素数对，第二种枚举有序素数对。
因 $a+b'<2U$，有 $c+d'>U/8$，从而 $c>U/16$。
所以对真正的前两个素数，剩余两素数中至少有一个的最小达标幂
$q\ge2^{U/16}$ 满足 $n\bmod q<8$。这就是代码的第三素数筛选。

每个剩余行先检查 (1)，通过时逐一测试全部 $9\le j\le n/2$ 是否满足 (2)。
所有必要条件的筛选都使用精确整数，既不需要分解大整数，也不需要浮点估计素数幂。

## 4. 复核有限计算

[验证器](check_index_eight.py) 只使用 Python 3.9 以上版本的标准库。在仓库根目录运行

```sh
python3 -I -B research/check_index_eight.py
```

两次复跑各用时约 11 至 14 秒。
预期输出为

```text
Verified 18 <= n < 2^43990
Two-prime bands 73, candidates 22798, screened rows 1370
Triangle survivors 472, largest row 69636, columns tested 469221
```

最后一带按递推式完整检查，故截止指数 43990 超过目标 40000。
第二行只统计两素数带，在第三素数筛选前按 CRT 代表元出现次数计数，
筛选后在每带去重。第三行统计所有带，包括开头直接检查的区间。
通过 (1) 的 472 行中，最大行为 69636。总计 469221 个候选列全部未通过 (2)。
若有任何一列同时通过两项检验，程序会抛出异常并给出 $(n,j)$。

综合第 2 节的解析界与本节的有限计算，在引用的谱高度定理成立的前提下，
第八阶没有反例。该论证只处理第八阶，并未解决原题的全部指标。
