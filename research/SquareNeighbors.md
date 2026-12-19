# 三阶情形中平方根两侧的整除限制

设 $3<j\le n/2$，并且 $\binom n3$ 与 $\binom nj$ 没有公共奇素因子。若
$n=\delta X^2$ 且 $\delta\in\{1,2\}$，则

$$
 H\in\{X-1,X+1\},\quad 0\le r\le\delta
 \quad\Longrightarrow\quad H\nmid j-r.
$$

若有一侧是素数幂，Lucas 条件给出矛盾。因此原题在这两族行的所有允许列上成立。上式也适用于合数 $H$，不要求其素因子都能触发 Lucas 条件。对应的 Lean 定理为
`Erdos699I3.i3_square_labels` 和 `Erdos699I3.i3_square_neighbor`，仅导入
`Erdos699.CubicValuation`。

## 推导

已知 $2^{18}\mid n$，故 $X$ 为偶数且 $X\ge350$。设 $H=X+e$，
$V=X-e$，其中 $e=\pm1$，则 $H-V=2e$，$HV=X^2-1$，$V\ge300$ 为奇数。令 $c=n-j$。已有的三阶整除条件为

$$
 n-1\mid 3j(j-1),\qquad
 (n-1)(n-2)\mid j(j-1)(j-2).
$$

若 $H\mid j$，取 $x=j$。若 $H\mid j-\delta$，取 $x=c$，此时仍有 $H\mid x$。两种选择均给出 $0<x<n-\delta$ 及
$n-2\mid x(x-1)(x-2)$。

### 平方

令 $N=n-2=HV-1$。上述条件在两个方向均推出
$V\mid x(x-1)(x+1)$。对 $x=j$ 用
$j(j-1)(j+1)=j(j-1)(j-2)+3j(j-1)$，对 $x=c$ 用 $c\equiv1-j\pmod{n-1}$。

设 $x=Hk$，则 $0<k<V$。由 $HV\equiv1\pmod N$ 及 $H\equiv2e\pmod V$ 可知

$$
 b=\frac{k(V-k)(2V-k)}N\in\mathbb Z_{>0},\qquad
 V\mid k(4k^2-1).
$$

因 $b\equiv-k^3\pmod V$，得 $4b+k=dV$，其中 $d>0$ 为整数。
由 $8k(V-k)\le2V^2<3N$ 推出 $4b+k<3V$。
若 $d=1$ 则消去 $V-k$ 得 $N=4k(2V-k)$，若 $d=2$ 则消去 $2V-k$ 得 $N=4k(V-k)$，均与 $N\equiv2\pmod4$ 矛盾。

### 两倍平方

此时 $N=n-1=2HV+1$，且 $3\nmid N$，所以 $N\mid x(x-1)$。
若 $H\mid j-1$，令 $j-1=Hk$。由 $2j<n$ 得 $0<k<V$，而 $N\mid k(2V-k)$ 与 $0<k(2V-k)\le V^2<N$ 矛盾。

对剩余两种余数，令 $x=Hk$，则 $0<k<2V$。由 $2HV\equiv-1\pmod N$ 可得
$b=k(k+2V)/N$ 为正整数。因 $8V^2<5N$，有 $b\le4$。
由 $x^2\equiv4b\pmod V$ 及 $V\mid x(x-1)(x-2)$ 得

$$
 V\mid x^2(x^2-1)(x^2-4),\qquad
 V\mid b(4b-1)(b-1).
$$

对于 $b=2,3,4$，右边正而至多为 $180<V$，故 $b=1$。
由 $V\mid x^2-4$ 和 $V\mid x(x-1)(x-2)$ 相减得
$V\mid6(x-2)$，继而 $12(k-e)=dV$，其中 $0\le d\le24$。
代入 $k(k+2V)=2HV+1$ 得
$(d^2+24d-288)V=24(12-d)e$。
右边绝对值不超过 $288<V$，必须有 $d=12$，此时左边为 $144V\ne0$，矛盾。

## 相关工作与范围

[Foundation-0 的三阶说明](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/cubic/README.md)
也讨论了两倍平方的相应限制。本证明对平方与两倍平方均适用。
若 $H$ 由若干素数幂组成，且这些素数幂允许不同余数，上述论证并未将该情形排除。这里没有给出整个三阶猜想的证明。
