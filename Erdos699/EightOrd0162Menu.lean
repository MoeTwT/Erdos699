module

public import Erdos699.EightHkPolePrices
public import Erdos699.EightNext25Price

/-!
# Additional determinant bounds for 0162

Each field gives a lower bound on one integer price. The six bounds at
2 and 3 use the same four levels as the three bounds at 2 and 5.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Nine Hk Hk.Next25

structure Prices (x : Quad) : Prop where
  h2 : 568640000000 ≤ pairPrice 5906 6202 0 408 16669 x.a x.b x.d
  h5 : 303680000000 ≤ pairPrice 6884 5381 0 290 16593 x.a x.b x.d
  h42 : 427960000000 ≤ pairPrice 5938 6104 0 286 17211 x.a x.b x.d
  h46 : 536340000000 ≤ pairPrice 6448 5727 0 574 16037 x.a x.b x.d
  h48 : 322110000000 ≤ price25 5967 5257 123 35157 x.a x.c
  h49 : 265920000000 ≤ pairPrice 7203 4862 0 434 16221 x.a x.b x.d
  h52 : 396830000000 ≤ pairPrice 7008 5307 0 367 16345 x.a x.b x.d
  h53 : 207450000000 ≤ price25 6316 4908 125 35035 x.a x.c
  h55 : 207800000000 ≤ price25 6260 4974 126 34981 x.a x.c

end Erdos699.Peaks.Eight.Ord0162
