#!/usr/bin/env python3
"""Check the two integer certificates in SevenBarrier.md using the standard library."""

# Each record consists of the grid weights, four row exponents,
# four paired coordinate exponents and the conic exponents.
CASES = {
    2: ([228,571,614,504,1061,1339,863,918,1238,767,768,865,696,700,744,520],
        [723,579,482,414], [285,286,330,53], [], 4106),
    3: ([228,571,1690,1420,526,340,683,1285,864,547,601,1252,555,583,653,1218],
        [1049,485,415,430], [132,153,190,361], [286,33,33], 4755),
}
CONICS = [(1,0,1,-3,-3,2), (2,3,3,-14,-18,24), (3,3,2,-18,-14,24)]
LEVELS = {2: 2286, 3: 1829, 5: 1534}
PAIRS = [(3,1829,2,1731), (3,1710,2,2286), (2,1789,5,1780), (2,2011,5,1725),
         (2,2189,5,1534), (5,2074,3,1508), (5,1873,3,1678), (5,1418,3,2011),
         (2,1668,5,2076), (2,2300,5,1422)]


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(k, data):
    weights, rows, axes, conics, degree = data
    labels = [(x, t-x) for t in range(7) for x in range(t//2+1)]
    require(len(weights) == len(labels) and min(weights) >= 0, "Grid weights")
    w = dict(zip(labels, weights))
    w.update({(y,x): w[x,y] for x,y in labels})
    totals = [sum(w[x,t-x] for x in range(t+1)) for t in range(7)]
    target = [4800]*7
    for p, t in zip((2,3,5), (0,1,k)):
        target[t] -= 2*LEVELS[p]
    require(totals == target, "Row totals")
    offsets = [i for i in range(7) if i not in (0,1,k)]
    curves = [(1,m,{(x,y) for x,y in w if x+y == t}) for t,m in zip(offsets,rows)]
    curves.extend((1,m,{p for p in w if p[i] == a})
                  for a,m in enumerate(axes) for i in (0,1))
    for exponent, (a,b,c,d,e,f) in zip(conics,CONICS):
        require(4*a*c*f - a*e*e - c*d*d - b*b*f + b*d*e != 0, "Singular conic")
        zeros = {(x,y) for x,y in w if a*x*x+b*x*y+c*y*y+d*x+e*y+f == 0}
        curves.append((2, exponent, zeros))
    require(all(m >= 0 and sum(w[p] for p in zeros) <= 4800*d
                for d,m,zeros in curves), "Weight of a component")
    require(all(sum(m for _,m,zeros in curves if p in zeros) >= w[p]
                for p in w), "Pointwise domination")
    require(sum(d*m for d,m,_ in curves) == degree < 4800, "Total degree")
    print(f"Offsets (0,1,{k}): 28 weights, {len(curves)} components, degree {degree}/4800.")


if __name__ == "__main__":
    require(all(LEVELS[p] <= u or LEVELS[q] <= v for p,u,q,v in PAIRS), "Pair bounds")
    for index, record in CASES.items():
        verify(index, record)
