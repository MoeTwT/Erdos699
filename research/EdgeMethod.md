# 剩余非三阶列的指数界

入口 `Erdos699.edge_powers`。设 $i<j\le n/2$，$n\ge 2^{1024}$，且 $G=\gcd(\binom ni,\binom nj)$ 没有大于等于 $i$ 的素因子。则下表各列中有 $n^a<j^b$。

| $i$ | $a$ | $b$ |
|---|---|---|
| 4 | 14 | 25 |
| 5 | 37 | 50 |
| 6 | 5 | 8 |
| 7 | 4 | 5 |
| 8 | 2 | 3 |
| 9 | 4 | 5 |
| 14 | 8 | 9 |

`UnequalTriangle.lean` 沿用 `Triangle.lean` 的整除论证，取 $j$ 一侧长 $u$，另两侧长 $v$。令 $m=u+2v+1-i$，可得

$$
n^{im}\le i^{im}j^{u(u+1)/2}n^{v(v+1)}G^m.
$$

对第 4 列直接使用 $n^4\le j^4G$。对第 5、6、7、8、9、14 列依次取 $(u,v)=(4,3),(5,3),(5,4),(7,4),(7,5),(10,9)$。

`EdgeLow.lean` 由项目中的非对称 Padé 估计导出两个小素数集的幂次上界，`EdgeCRT.lean` 用精确模逆元补足较小的 37 个区间。对第 8、9 列放宽到前 10 项，对第 14 列放宽到前 15 项，分别借用 `TenGraph` 与 `SlotGraph15` 的指数和约束，较小区间借用 `TenMiddle` 与 `SlotMiddle`。

独立整数证书复算可运行 `python3 -I -B scripts/verify_edge.py Erdos699`。本结果只给出反例的必要条件。
