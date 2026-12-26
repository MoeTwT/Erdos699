module

public import Erdos699.FourteenEdges
public import Erdos699.FourteenPlasma

/-!
# Upper bound for the weighted peak levels

The tree splits on 186 inequalities. An internal node records the index of
an inequality, and the checker recomputes the six bounds on both children.
Only equal subtrees are shared. The initial bounds are all 1,000,000.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1000000

private def treeBranch3 : Tree :=
  (.split 24 (.split 62 .leaf .leaf) (.split 51 .leaf .leaf))

private def treeBranch9 : Tree :=
  (.split 70 (.split 35 (.split 63 .leaf .leaf) .leaf)
    (.split 36 .leaf (.split 35 .leaf .leaf)))

private def treeBranch38 : Tree :=
  (.split 59 (.split 23 (.split 60 (.split 5 (.split 61 .leaf .leaf) treeBranch3)
    (.split 24 (.split 62 treeBranch9 treeBranch9)
    (.split 70 (.split 51 (.split 63 (.split 105 (.split 52 .leaf .leaf) (.split 52 .leaf .leaf))
    (.split 52 (.split 132 .leaf .leaf) .leaf))
    (.split 63 (.split 105 .leaf .leaf) (.split 71 .leaf .leaf)))
    (.split 51 (.split 36 .leaf (.split 52 .leaf .leaf))
    (.split 36 .leaf (.split 71 .leaf .leaf))))))
    (.split 60 (.split 25 (.split 61 .leaf .leaf) (.split 61 .leaf .leaf))
    (.split 25 (.split 70 (.split 63 .leaf .leaf) (.split 36 .leaf .leaf)) .leaf)))
    (.split 86 (.split 87 (.split 23 .leaf .leaf) (.split 23 .leaf .leaf))
    (.split 23 (.split 24 (.split 36 .leaf .leaf) (.split 36 .leaf .leaf))
    (.split 25 .leaf .leaf))))

private def treeBranch65 : Tree :=
  (.split 23 (.split 26 (.split 5 (.split 64 .leaf .leaf)
    (.split 24 (.split 62 (.split 35 (.split 65 (.split 106 .leaf (.split 133 .leaf .leaf)) .leaf) .leaf)
    (.split 35 (.split 65 (.split 106 .leaf .leaf) .leaf) (.split 65 .leaf .leaf)))
    (.split 51 (.split 65 (.split 52 .leaf .leaf) .leaf) .leaf)))
    (.split 5 (.split 53 .leaf .leaf) treeBranch3))
    (.split 26 (.split 25 (.split 37 (.split 64 .leaf .leaf) (.split 65 .leaf .leaf))
    (.split 64 (.split 14 .leaf .leaf) (.split 14 .leaf .leaf)))
    (.split 25 (.split 37 (.split 53 .leaf .leaf) (.split 5 .leaf .leaf))
    (.split 53 (.split 14 .leaf .leaf) (.split 14 .leaf .leaf)))))

private def treeBranch107 : Tree :=
  (.split 2 (.split 37 .leaf .leaf) (.split 109 .leaf .leaf))

private def treeBranch123 : Tree :=
  (.split 88 (.split 23 (.split 5 (.split 2 .leaf .leaf)
    (.split 24 (.split 134 (.split 62 .leaf .leaf) (.split 35 .leaf .leaf))
    (.split 51 (.split 52 (.split 135 .leaf .leaf) .leaf) (.split 71 .leaf .leaf))))
    (.split 25 (.split 37 (.split 2 .leaf .leaf)
    (.split 5 .leaf
    (.split 136 (.split 72 (.split 89 .leaf .leaf) (.split 8 .leaf .leaf)) .leaf)))
    (.split 2 (.split 14 .leaf .leaf)
    (.split 14 (.split 66 .leaf .leaf) (.split 66 .leaf .leaf)))))
    (.split 108 (.split 7 (.split 27 treeBranch107 (.split 2 .leaf .leaf))
    (.split 27 (.split 67 (.split 8 .leaf .leaf) (.split 90 .leaf .leaf))
    (.split 67 .leaf .leaf)))
    (.split 110 (.split 27 (.split 111 (.split 8 .leaf .leaf) (.split 112 .leaf .leaf))
    (.split 111 .leaf .leaf))
    (.split 113 (.split 137 .leaf .leaf) (.split 16 .leaf .leaf)))))

private def treeBranch134 : Tree :=
  (.split 3 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf))

private def treeBranch137 : Tree :=
  (.split 6 (.split 2 .leaf .leaf) (.split 38 .leaf .leaf))

private def treeBranch140 : Tree :=
  (.split 6 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf))

private def treeBranch150 : Tree :=
  (.split 69 (.split 107 treeBranch123
    (.split 39 (.split 19 (.split 7 (.split 2 .leaf .leaf) (.split 67 .leaf .leaf))
    (.split 20 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf)))
    (.split 40 .leaf .leaf)))
    (.split 39 (.split 12 (.split 19 (.split 7 (.split 3 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
    (.split 3 (.split 67 .leaf .leaf) (.split 13 .leaf .leaf)))
    (.split 20 treeBranch134 treeBranch134))
    (.split 19 (.split 7 treeBranch137 (.split 6 (.split 67 .leaf .leaf) .leaf))
    (.split 20 treeBranch140 treeBranch140)))
    (.split 40 (.split 12 (.split 3 .leaf .leaf) (.split 6 .leaf .leaf))
    (.split 12 (.split 138 .leaf .leaf) (.split 139 .leaf .leaf)))))

private def treeBranch194 : Tree :=
  (.split 0 .leaf (.split 122 .leaf .leaf))

private def treeBranch202 : Tree :=
  (.split 108 (.split 7 (.split 27 treeBranch107 (.split 2 (.split 74 .leaf .leaf) (.split 74 .leaf .leaf)))
    (.split 27 (.split 0 (.split 90 (.split 73 .leaf .leaf) .leaf)
    (.split 90 (.split 8 (.split 5 .leaf (.split 91 (.split 119 .leaf .leaf) .leaf)) .leaf)
    (.split 120 (.split 8 .leaf .leaf) (.split 8 .leaf .leaf))))
    (.split 74 (.split 0 .leaf (.split 120 .leaf .leaf)) (.split 0 .leaf .leaf))))
    (.split 110 (.split 27 (.split 112 (.split 0 .leaf (.split 8 (.split 121 .leaf .leaf) .leaf)) treeBranch194)
    (.split 74 treeBranch194 (.split 0 .leaf .leaf)))
    (.split 113 (.split 141 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))
    (.split 142 .leaf .leaf))))

private def treeBranch209 : Tree :=
  (.split 107 (.split 88 (.split 23 (.split 140 (.split 5 .leaf (.split 24 .leaf .leaf))
    (.split 115 (.split 2 .leaf .leaf) (.split 0 .leaf (.split 71 .leaf .leaf))))
    (.split 25 (.split 37 (.split 2 .leaf (.split 66 .leaf .leaf))
    (.split 0 (.split 73 .leaf .leaf)
    (.split 5 .leaf
    (.split 72 (.split 116 (.split 89 (.split 117 .leaf .leaf) .leaf) (.split 118 .leaf .leaf))
    (.split 8 (.split 118 .leaf .leaf) .leaf)))))
    (.split 2 (.split 14 .leaf .leaf)
    (.split 14 (.split 66 .leaf (.split 0 .leaf .leaf)) (.split 66 .leaf .leaf)))))
    treeBranch202)
    (.split 39 (.split 19 (.split 7 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))
    (.split 75 (.split 20 .leaf .leaf) (.split 0 .leaf .leaf)))
    (.split 40 .leaf .leaf)))

private def treeBranch216 : Tree :=
  (.split 13 (.split 0 .leaf .leaf) .leaf)

private def treeBranch226 : Tree :=
  (.split 6 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))

private def treeBranch236 : Tree :=
  (.split 39 (.split 12 (.split 19 (.split 7 (.split 3 (.split 2 .leaf (.split 0 .leaf .leaf))
    (.split 2 .leaf (.split 13 .leaf .leaf)))
    (.split 3 (.split 0 (.split 4 .leaf .leaf) (.split 4 (.split 143 .leaf .leaf) .leaf))
    treeBranch216))
    (.split 75 (.split 20 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf))
    (.split 3 (.split 0 (.split 4 .leaf .leaf) (.split 4 (.split 144 .leaf .leaf) .leaf))
    treeBranch216)))
    (.split 19 (.split 7 treeBranch137 treeBranch226)
    (.split 75 (.split 20 (.split 6 .leaf .leaf) (.split 6 .leaf .leaf)) treeBranch226)))
    (.split 40 (.split 12 (.split 92 .leaf .leaf) (.split 92 .leaf .leaf))
    (.split 145 (.split 12 .leaf .leaf) (.split 12 .leaf .leaf))))

private def treeBranch280 : Tree :=
  (.split 8 (.split 5 .leaf .leaf) .leaf)

private def treeBranch310 : Tree :=
  (.split 17 (.split 0 (.split 91 (.split 73 .leaf .leaf) (.split 73 .leaf .leaf))
    (.split 91 (.split 157 (.split 158 (.split 72 (.split 5 .leaf (.split 89 (.split 117 .leaf .leaf) (.split 159 .leaf .leaf)))
    treeBranch280)
    (.split 160 treeBranch280 treeBranch280))
    (.split 94 (.split 8 (.split 5 .leaf (.split 119 .leaf .leaf)) .leaf)
    (.split 8 (.split 5 .leaf (.split 95 .leaf .leaf)) .leaf)))
    (.split 161 (.split 8 (.split 5 (.split 162 .leaf .leaf)
    (.split 121 (.split 95 (.split 163 .leaf .leaf) .leaf) (.split 95 .leaf .leaf)))
    .leaf)
    (.split 43 (.split 8 .leaf .leaf) (.split 8 .leaf .leaf)))))
    (.split 123 (.split 94 (.split 0 .leaf (.split 72 .leaf .leaf))
    (.split 0 .leaf (.split 164 .leaf .leaf)))
    (.split 0 .leaf (.split 29 (.split 165 .leaf .leaf) treeBranch280))))

private def treeBranch340 : Tree :=
  (.split 0 .leaf (.split 29 .leaf .leaf))

private def treeBranch343 : Tree :=
  (.split 7 (.split 2 (.split 14 (.split 0 .leaf (.split 96 (.split 41 .leaf .leaf) (.split 41 .leaf .leaf)))
    (.split 0 .leaf (.split 9 (.split 97 .leaf .leaf) (.split 41 .leaf .leaf))))
    (.split 14 (.split 0 .leaf
    (.split 96 (.split 42 (.split 27 (.split 28 .leaf .leaf) .leaf)
    (.split 27 (.split 93 .leaf .leaf) .leaf))
    (.split 42 (.split 28 .leaf .leaf) (.split 166 (.split 93 .leaf .leaf) .leaf))))
    (.split 0 .leaf
    (.split 9 (.split 42 (.split 97 .leaf .leaf) (.split 97 .leaf .leaf))
    (.split 42 (.split 28 .leaf .leaf) (.split 30 .leaf .leaf))))))
    (.split 17 (.split 14 (.split 0 .leaf (.split 96 (.split 43 .leaf .leaf) (.split 43 .leaf .leaf)))
    (.split 0 .leaf (.split 9 (.split 43 .leaf .leaf) .leaf)))
    (.split 14 treeBranch340 treeBranch340)))

private def treeBranch345 : Tree :=
  (.split 23 (.split 147 (.split 5 (.split 7 .leaf .leaf)
    (.split 24 (.split 148 .leaf .leaf) (.split 149 .leaf .leaf)))
    (.split 115 (.split 7 (.split 2 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))
    (.split 17 .leaf .leaf))
    (.split 17 (.split 88 (.split 0 .leaf (.split 150 .leaf .leaf))
    (.split 0 .leaf (.split 151 .leaf .leaf)))
    (.split 152 (.split 0 .leaf (.split 116 .leaf .leaf)) (.split 0 .leaf .leaf)))))
    (.split 25 (.split 7 (.split 37 (.split 2 (.split 0 .leaf (.split 41 .leaf .leaf))
    (.split 0 .leaf
    (.split 42 (.split 28 .leaf .leaf) (.split 93 (.split 153 .leaf .leaf) .leaf))))
    (.split 123 (.split 94 (.split 0 .leaf (.split 5 .leaf .leaf))
    (.split 0 .leaf (.split 154 .leaf .leaf)))
    (.split 0 .leaf
    (.split 155 (.split 42 .leaf (.split 156 .leaf .leaf))
    (.split 42 .leaf (.split 8 .leaf .leaf))))))
    treeBranch310)
    treeBranch343))

private def treeBranch358 : Tree :=
  (.split 17 (.split 0 .leaf (.split 43 .leaf .leaf)) treeBranch340)

private def treeBranch368 : Tree :=
  (.split 54 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))

private def treeBranch392 : Tree :=
  (.split 68 (.split 56 (.split 0 .leaf
    (.split 10 (.split 9 .leaf .leaf)
    (.split 9 (.split 54 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))
    (.split 1 (.split 30 .leaf .leaf) (.split 30 (.split 21 .leaf .leaf) .leaf)))))
    (.split 0 .leaf
    (.split 44 (.split 9 treeBranch368
    (.split 2 .leaf (.split 45 (.split 30 .leaf .leaf) (.split 30 .leaf .leaf))))
    (.split 9 treeBranch368
    (.split 2 (.split 99 .leaf .leaf) (.split 1 .leaf (.split 30 .leaf .leaf)))))))
    (.split 46 (.split 1 (.split 0 .leaf (.split 9 .leaf .leaf))
    (.split 47 (.split 77 .leaf .leaf)
    (.split 9 (.split 54 .leaf .leaf)
    (.split 30 (.split 11 .leaf (.split 100 .leaf .leaf)) .leaf))))
    (.split 1 .leaf
    (.split 11 .leaf (.split 9 (.split 54 .leaf .leaf) (.split 78 .leaf .leaf))))))

private def treeBranch399 : Tree :=
  (.split 48 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))

private def treeBranch419 : Tree :=
  (.split 13 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))

private def treeBranch433 : Tree :=
  (.split 7 (.split 3 (.split 2 (.split 0 .leaf
    (.split 4 (.split 15 (.split 41 .leaf .leaf) (.split 41 .leaf .leaf))
    (.split 49 .leaf .leaf)))
    (.split 0 .leaf
    (.split 4 (.split 15 (.split 31 (.split 50 .leaf .leaf) (.split 50 .leaf .leaf))
    (.split 31 (.split 28 .leaf .leaf)
    (.split 32 (.split 55 .leaf .leaf) (.split 55 .leaf .leaf))))
    (.split 49 (.split 31 .leaf .leaf) (.split 31 .leaf .leaf)))))
    (.split 2 treeBranch419
    (.split 13 (.split 0 .leaf (.split 31 .leaf (.split 55 .leaf .leaf)))
    (.split 0 .leaf (.split 31 .leaf .leaf)))))
    (.split 17 (.split 3 (.split 0 (.split 4 .leaf .leaf)
    (.split 4 (.split 43 .leaf .leaf) (.split 49 .leaf .leaf)))
    treeBranch419)
    (.split 3 (.split 0 .leaf (.split 4 (.split 29 .leaf .leaf) (.split 29 .leaf .leaf)))
    treeBranch419)))

private def treeBranch436 : Tree :=
  (.split 1 .leaf (.split 21 .leaf .leaf))

private def treeBranch456 : Tree :=
  (.split 2 .leaf (.split 45 .leaf .leaf))

private def treeBranch463 : Tree :=
  (.split 2 .leaf (.split 1 .leaf .leaf))

private def treeBranch473 : Tree :=
  (.split 2 .leaf (.split 83 .leaf .leaf))

private def treeBranch478 : Tree :=
  (.split 56 (.split 0 .leaf
    (.split 4 (.split 10 (.split 15 .leaf .leaf)
    (.split 15 (.split 50 (.split 82 .leaf .leaf) treeBranch436)
    (.split 1 (.split 32 (.split 167 .leaf .leaf) .leaf)
    (.split 32 (.split 21 (.split 124 .leaf .leaf) .leaf)
    (.split 21 (.split 168 .leaf .leaf) .leaf)))))
    (.split 10 .leaf
    (.split 49 (.split 1 .leaf (.split 169 .leaf .leaf))
    (.split 83 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))))))
    (.split 0 .leaf
    (.split 4 (.split 44 (.split 15 (.split 50 (.split 82 .leaf .leaf) treeBranch456)
    (.split 2 .leaf (.split 45 (.split 32 .leaf .leaf) (.split 32 .leaf .leaf))))
    (.split 15 (.split 50 (.split 82 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) treeBranch463)
    (.split 2 (.split 99 .leaf .leaf)
    (.split 1 (.split 32 .leaf .leaf)
    (.split 32 (.split 101 .leaf .leaf) (.split 101 .leaf .leaf))))))
    (.split 49 (.split 44 treeBranch456 treeBranch463) (.split 44 treeBranch473 treeBranch473)))))

private def treeBranch513 : Tree :=
  (.split 1 .leaf (.split 11 .leaf .leaf))

private def treeBranch519 : Tree :=
  (.split 3 (.split 46 (.split 1 (.split 0 .leaf (.split 4 (.split 15 .leaf .leaf) .leaf))
    (.split 4 (.split 47 (.split 77 .leaf (.split 15 .leaf .leaf))
    (.split 15 (.split 50 (.split 82 .leaf .leaf) (.split 11 .leaf .leaf))
    (.split 11 .leaf (.split 32 (.split 124 .leaf .leaf) (.split 100 .leaf .leaf)))))
    (.split 47 (.split 77 .leaf .leaf)
    (.split 49 (.split 11 .leaf .leaf) (.split 83 .leaf .leaf)))))
    (.split 1 (.split 0 .leaf .leaf)
    (.split 11 (.split 4 .leaf .leaf)
    (.split 4 (.split 15 (.split 50 .leaf .leaf) (.split 78 .leaf .leaf))
    (.split 49 .leaf .leaf)))))
    (.split 13 (.split 46 (.split 1 (.split 0 .leaf .leaf)
    (.split 47 .leaf (.split 11 .leaf (.split 170 .leaf .leaf))))
    treeBranch513)
    (.split 46 (.split 1 (.split 0 .leaf .leaf) (.split 47 .leaf .leaf)) treeBranch513)))

private def treeBranch523 : Tree :=
  (.split 0 .leaf (.split 58 .leaf .leaf))

private def treeBranch532 : Tree :=
  (.split 0 .leaf (.split 125 .leaf .leaf))

private def treeBranch568 : Tree :=
  (.split 68 (.split 56 (.split 0 .leaf
    (.split 58 (.split 10 .leaf (.split 1 .leaf .leaf)) (.split 33 .leaf .leaf)))
    (.split 0 .leaf
    (.split 44 (.split 33 treeBranch456
    (.split 2 .leaf
    (.split 45 (.split 171 .leaf .leaf) (.split 57 .leaf (.split 84 .leaf .leaf)))))
    (.split 33 treeBranch463
    (.split 2 (.split 99 .leaf .leaf)
    (.split 1 .leaf (.split 101 .leaf (.split 84 .leaf .leaf))))))))
    (.split 46 (.split 1 (.split 0 .leaf (.split 33 .leaf .leaf))
    (.split 47 (.split 77 .leaf .leaf)
    (.split 33 (.split 11 .leaf (.split 172 .leaf .leaf))
    (.split 11 .leaf (.split 84 (.split 100 (.split 173 .leaf .leaf) .leaf) .leaf)))))
    (.split 1 .leaf
    (.split 11 .leaf (.split 33 (.split 78 .leaf .leaf) (.split 78 .leaf .leaf))))))

private def treeBranch580 : Tree :=
  (.split 76 (.split 7 (.split 6 (.split 2 treeBranch523
    (.split 0 .leaf
    (.split 31 (.split 33 .leaf (.split 28 .leaf .leaf))
    (.split 33 (.split 55 .leaf .leaf) (.split 55 (.split 84 .leaf .leaf) .leaf)))))
    (.split 38 (.split 2 .leaf .leaf) treeBranch532))
    (.split 6 treeBranch358 (.split 17 (.split 0 .leaf .leaf) treeBranch340)))
    (.split 6 treeBranch568
    (.split 68 (.split 38 (.split 56 (.split 58 .leaf .leaf) (.split 0 .leaf .leaf)) treeBranch532)
    (.split 46 (.split 1 (.split 0 .leaf .leaf)
    (.split 47 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf)))
    (.split 1 .leaf (.split 11 .leaf (.split 174 .leaf .leaf)))))))

private def treeBranch586 : Tree :=
  (.split 10 .leaf (.split 21 .leaf .leaf))

private def treeBranch593 : Tree :=
  (.split 1 .leaf (.split 4 .leaf .leaf))

private def treeBranch614 : Tree :=
  (.split 12 (.split 79 (.split 80 (.split 3 (.split 57 (.split 0 .leaf (.split 4 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))
    (.split 4 (.split 10 .leaf (.split 21 (.split 15 .leaf .leaf) (.split 15 .leaf .leaf)))
    treeBranch586))
    (.split 13 (.split 57 (.split 0 .leaf .leaf) treeBranch586)
    (.split 57 (.split 0 .leaf .leaf) (.split 10 .leaf .leaf))))
    (.split 3 (.split 48 treeBranch593 treeBranch593) (.split 13 treeBranch399 treeBranch399)))
    (.split 81 (.split 3 (.split 1 .leaf (.split 4 (.split 175 .leaf .leaf) .leaf))
    (.split 13 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))
    .leaf))
    (.split 79 (.split 80 (.split 6 (.split 57 treeBranch523 (.split 58 (.split 10 .leaf .leaf) .leaf))
    (.split 38 (.split 58 .leaf .leaf) .leaf))
    (.split 6 treeBranch399 treeBranch399))
    (.split 81 (.split 6 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)) .leaf)))

private def treeBranch616 : Tree :=
  (.split 69 (.split 146 treeBranch345
    (.split 98 (.split 76 (.split 7 (.split 2 (.split 0 .leaf (.split 41 (.split 9 .leaf .leaf) (.split 9 .leaf .leaf)))
    (.split 0 .leaf
    (.split 31 (.split 9 (.split 28 .leaf .leaf) (.split 28 .leaf .leaf))
    (.split 9 (.split 54 .leaf .leaf) (.split 30 (.split 55 .leaf .leaf) .leaf)))))
    treeBranch358)
    treeBranch392)
    (.split 79 (.split 80 (.split 57 (.split 0 .leaf (.split 10 .leaf .leaf))
    (.split 10 .leaf (.split 21 (.split 9 .leaf .leaf) .leaf)))
    treeBranch399)
    (.split 81 (.split 1 .leaf .leaf) .leaf))))
    (.split 98 (.split 12 (.split 76 treeBranch433
    (.split 68 (.split 3 treeBranch478
    (.split 13 (.split 56 (.split 0 .leaf (.split 10 .leaf treeBranch436))
    (.split 0 .leaf (.split 44 treeBranch456 treeBranch463)))
    (.split 56 (.split 0 .leaf (.split 10 .leaf (.split 102 .leaf .leaf)))
    (.split 0 .leaf (.split 44 (.split 102 .leaf .leaf) (.split 102 .leaf .leaf))))))
    treeBranch519))
    treeBranch580)
    treeBranch614))

private def treeBranch618 : Tree :=
  (.split 104 (.split 85 (.split 69 (.split 34 treeBranch38 treeBranch65)
    (.split 34 (.split 59 (.split 12 (.split 60 (.split 61 .leaf .leaf) (.split 3 .leaf .leaf))
    (.split 60 (.split 61 .leaf .leaf) (.split 6 .leaf .leaf)))
    (.split 86 (.split 12 .leaf .leaf) (.split 12 .leaf .leaf)))
    (.split 12 (.split 26 (.split 64 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf))
    (.split 3 (.split 53 (.split 4 .leaf .leaf) .leaf) (.split 53 .leaf .leaf)))
    (.split 26 (.split 6 (.split 64 .leaf .leaf) (.split 38 .leaf .leaf))
    (.split 6 (.split 53 .leaf .leaf) (.split 38 .leaf .leaf))))))
    treeBranch150)
    (.split 114 (.split 69 treeBranch209 treeBranch236) treeBranch616))

private def treeBranch645 : Tree :=
  (.split 177 (.split 85 (.split 34 (.split 59 (.split 103 .leaf .leaf) (.split 87 .leaf .leaf))
    (.split 103 (.split 26 .leaf .leaf) (.split 26 .leaf .leaf)))
    (.split 39 (.split 103 (.split 19 (.split 7 .leaf .leaf) (.split 20 .leaf .leaf))
    (.split 178 (.split 126 .leaf .leaf) (.split 126 .leaf .leaf)))
    (.split 40 .leaf .leaf)))
    (.split 179 (.split 34 (.split 59 (.split 127 (.split 60 .leaf .leaf) .leaf) (.split 87 .leaf .leaf))
    (.split 127 (.split 26 .leaf (.split 180 .leaf .leaf)) (.split 128 .leaf .leaf)))
    (.split 181 (.split 34 (.split 128 .leaf .leaf) .leaf)
    (.split 182 (.split 34 .leaf .leaf) (.split 183 .leaf .leaf)))))

private def treeBranch651 : Tree :=
  (.split 18 (.split 7 .leaf .leaf) (.split 22 .leaf .leaf))

private def treeBranch680 : Tree :=
  (.split 114 (.split 39 (.split 19 treeBranch651 (.split 75 (.split 22 .leaf .leaf) (.split 22 .leaf .leaf)))
    (.split 40 (.split 92 .leaf .leaf) (.split 184 .leaf .leaf)))
    (.split 98 (.split 76 (.split 18 (.split 7 (.split 2 .leaf .leaf) (.split 17 .leaf .leaf))
    (.split 22 (.split 17 .leaf .leaf) (.split 17 .leaf .leaf)))
    (.split 18 (.split 68 (.split 129 .leaf (.split 185 .leaf .leaf))
    (.split 46 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))
    (.split 22 treeBranch513 (.split 130 .leaf .leaf))))
    (.split 79 (.split 18 (.split 80 (.split 129 .leaf .leaf) (.split 48 .leaf .leaf))
    (.split 22 (.split 1 .leaf .leaf) (.split 130 .leaf .leaf)))
    (.split 81 (.split 22 .leaf .leaf) .leaf))))

private def tree : Tree :=
  (.split 131 treeBranch618
    (.split 176 treeBranch645
    (.split 104 (.split 85 (.split 34 (.split 59 (.split 18 .leaf .leaf) (.split 86 .leaf .leaf))
    (.split 26 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf)))
    (.split 39 (.split 19 treeBranch651 (.split 22 (.split 20 .leaf .leaf) (.split 20 .leaf .leaf)))
    (.split 40 .leaf .leaf)))
    treeBranch680)))

private theorem valid : check Plasma.m 305990000 edges tree = true := by decide +kernel

theorem by_edges {n : ℕ} {pos : ℕ → ℕ} (hn : 14 ≤ n)
    (ht : ∀ p, pos p < 14) (hd : ∀ p, Slots.top n 14 p ∣ n-pos p)
    (hE : Holds n edges) :
    (∑ p ∈ indices 14, Plasma.m (pos p) * Nat.clog n ((Slots.top n 14 p)^1000000)) ≤ 305990000 :=
  check_sound hn ht hd (by intro s hs; interval_cases s <;> decide) hE valid

end Erdos699.Peaks.Fourteen
