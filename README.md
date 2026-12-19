# Erdős 第 699 题的 Lean 研究

**原命题尚未证明，也没有找到反例。** 工作流通过表示仓库内已完成的证明通过编译和公理审计。运行摘要会单独报告原命题的状态。

对于任意自然数 $1\le i<j\le n/2$，是否总有素数 $p\ge i$ 同时整除 $\binom ni$ 和 $\binom nj$？

[上游原文](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/699.lean) 的主命题完整保存在 [Target.lean](Erdos699/Target.lean) 的 `Erdos699.Statement` 中。它是一个命题定义，没有被当作假设使用。上游另列的严格加强版允许有限个例外，要求 $p>i$。

## 已经通过 Lean 的结果

| 结果 | 代码 |
|---|---|
| $i=1,2$ 或 $j^2<n$ 时原命题成立 | [Small](Erdos699/Small.lean) 和 [LeeBasic](Erdos699/LeeBasic.lean) |
| 若没有公共素因子 $p>i$，则每个 $2k\le i$ 都满足 $\binom nk\le n^{2\pi(i)}$ | [Split](Erdos699/Split.lean) |
| 存在统一的 $I$，当 $i\ge I$ 时，对任意合法 $n,j$ 均有公共素因子 $p>i$ | [LargeIndex](Erdos699/LargeIndex.lean) 和 [Linear](Erdos699/Linear.lean) |
| 若 $i\ge122$，令 $k=\lfloor i/2\rfloor$，严格结论的反例必有 $n\le n^{k-2\pi(i)}\le k^k$。此范围内只有有限多个可能的反例行 | [IndexBound](Erdos699/IndexBound.lean) |
| 当 $i=3$ 时，原命题的反例必有 $4\mid n$、$2j<n$、$(n-1)^2(n-2)^2<81j^5$ 和 $(n-1)^3(n-2)^2<1331(n-2j)^6$ | [CubicEdge](Erdos699/CubicEdge.lean) 和 [CubicCenter](Erdos699/CubicCenter.lean) |

[Reduction](Erdos699/Reduction.lean) 证明了原命题与剩余情形的**双向等价**。它没有证明剩余情形。大指标的统一阈值没有算出，有限性也不能排除全部例外。

### 与第二个下标无关的估计

令 $W=\binom ni$，$A=\binom nk$，$X=\binom jk\binom{n-j}{i-k}$。Vandermonde 恒等式给出 $X\le W$。假设没有公共素因子 $p>i$。对每个 $p>i$，分两种情况比较 $WA$ 与 $X$ 的 $p$ 进赋值。

* 若 $p\nmid A$，由 $W\mid\binom nj X$ 可得 $v_p(W)\le v_p(X)$。
* 若 $p\mid A$，长度为 $i$ 的连续整数中至多有一个 $p$ 的倍数。于是 $p\nmid\binom{n-k}{i-k}$，且 $v_p(W)=v_p(A)$。通过二项式系数乘法恒等式，$X$ 的两个因子各自至少含有 $p^{v_p(A)}$。

所以 $WA$ 中由 $p>i$ 组成的部分整除 $X$。其余每个素数对 $W,A$ 分别贡献至多 $n$，消去 $W$ 即得估计。取 $k=\lfloor i/2\rfloor$，结合切比雪夫素数计数上界可得随 $i$ 增大的反例必须有 $n/i$ 有界。弱素数定理保证此时充分大的 $n$ 在 $(n-i,n]$ 内有素数，产生矛盾。

## 复核

使用 Lean 4.36.0 和锁定版本的 Mathlib。安装 elan 后运行以下命令。

```sh
lake exe cache get
scripts/verify.sh
scripts/verify.sh --require-solution
```

最后一条会在原定理缺失时返回非零。审计逐个检查项目中的定理及其传递公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。若出现 `Erdos699.erdos_699`，还会核对它的类型是否精确匹配原命题。CI 在推送、拉取请求和手动触发时运行。

## 来源和范围

* [Erdős Problems #699](https://www.erdosproblems.com/699) 收录了原问题和部分进展。
* [Paul Lee 的 Lean 证明](https://github.com/Paulee314/erdos699-lean/tree/b45542b556275d0dbcd9275ca9b4b341d0f47337/Erdos699) 提供了 LeeBasic 和 LeeI3。后者改用 Mathlib 4.36 的赋值接口。上游题目与这两个文件沿用 [Apache 2.0 许可](LICENSES/Apache-2.0.txt)。
* [Edwin Jongsma](https://github.com/dionyziuz/erdos699-palomar) 已形式化有界比值情形。此处用 Mathlib 4.36 的弱素数定理直接推导了严格版本。
* [Plasma AI 的研究记录](https://erdosproblems.ai/wiki/research/erdos_699)、[有效有限性手稿](https://github.com/zpx320/erdos-699) 和 [Foundation-0 的计算研究](https://github.com/Foundation-0/math0/blob/c39907d7ce752152622434be0f06df784a316293/studies/erdos-open-progress/erdos_699/README.md) 讨论了更具体的范围和界。这里没有把这些手稿或计算结果当作 Lean 证明的前提，也不主张结果的优先权。
