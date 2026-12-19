# 三阶整数覆盖中的第二个平方

令 \(G=(n,j),N=n/G,J=j/G,K=N-J\)，并沿用 CubicCover 的正整数 \(X,C,q\)。
在 CubicCoverConvergent.lean 中，`Data.second_square` 在原覆盖条件下证明存在自然数 \(T\) 满足
\[
 T^2=4CX+9q^2,\qquad 2XT=3q^2G+2CN .
\]
`Data.short_square_residue` 在另有 \(XG\le N, qG<2X\) 时证明存在正整数 \(T\)，使
\[
 TG^2<8N,\qquad 2XT+CN(GN)=4GX^3+2CN.
\]
这里第二条定理内部取用了第一条中的同一个 \(T\)。

以下为纸笔推论。实际覆盖中 \((GN-1)X=3JK\)，故由 \(4JK\le N^2\) 和 \(GN\ge4\) 有 \(XG\le N\)。另一条件由 CubicGap 的 `Data.short` 得到。令 \(d=(N,2X), M=N/d\)。因 \((J,N)=(K,N)=1\)，\((X,N)\mid3\)，故 \(d\le6\)。第二个等式给出
\(M\mid 2GX^2-T\)。又因 \(GN>2\)，其商 \(a=(2GX^2-T)/M\) 为正整数。因此
\[
 0<\frac{2X^2}{M}-\frac aG=\frac{T}{MG}<\frac{8d}{G^3}\le\frac{48}{G^3}.
\]
若 \(G\ge96\)，右端至多为 \(1/(2G^2)\)。由 Legendre 连分数判据，\(a/G\) 约分后必为 \(2X^2/M\) 的收敛分数。这是一条必要条件，未能排除所有候选。
