# Additional line covers for the eighth column

[Plasma's proof of the all-degree obstruction at index eight](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/index_8_curve_obstruction) gives a weighted line cover for positions `1302` and four equal prime-power depths of 0.7. The certificates here apply the same argument to further choices of positions and depths.

Read a key in the order of the primes 2, 3, 5 and 7. Its digits give positions \(s_p\), and the four integers in `X` give normalized depths \(x_p=X_p/10^6\). Put

\[
a_t=1-\sum_{p:s_p=t} x_p,\qquad
\Delta=\{(i,j)\in\mathbf Z_{\ge0}^2:i+j<8\}.
\]

Suppose a nonzero polynomial \(F\in\mathbf C[X,Y]\) has multiplicity at least \(m_t\ge0\) at each point on row \(i+j=t\) of \(\Delta\). The certificates imply

\[
\deg F\ \ge\ \sum_{t=0}^7 a_t m_t.
\]

The integer `N` is a common denominator. The entries of `beta` give nonnegative point weights \(b_P\) in increasing order of \(i+j\), then of \(i\). Each entry \([A,B,C,w]\) of `lines` assigns weight \(u_L=w/N\) to the line \(A X+B Y=C\). The verifier checks

\[
\sum_{P\in\Delta,\ i+j=t} b_P\ge a_t,\quad
b_P\le\sum_{L\ni P}u_L,\quad
\sum_Lu_L\le1,\quad
\sum_{P\in L\cap\Delta}b_P\le1
\]

for every row, every point and every listed line, as applicable.

Remove all listed linear factors from the polynomial, counting repetitions. Each removal decreases the weighted sum of multiplicities by at most one and lowers the degree by one. Restrict the remaining polynomial to a listed line. The restriction is nonzero and has degree at most that of the polynomial. At any grid point on the line its order of vanishing is at least the plane multiplicity. Counting univariate roots with multiplicity now bounds the sum of the plane multiplicities on each listed line by the degree. Multiply by the line weights, sum over lines, and restore the removed factors. This bounds the weighted sum of point multiplicities by the original degree. The row inequalities give the claimed result.

Run `python3 verify_lines.py line_covers.json` for exact integer verification. The check certifies the polynomial obstruction at the specified numerical profiles. It leaves open whether any such profile can arise from binomial coefficients, and arithmetic estimates can still exclude individual profiles.
