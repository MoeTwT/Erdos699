module

public import Erdos699.EightOrd0162Menu
public import Erdos699.EightOrd0162Real2
public import Erdos699.EightOrd0162Real5
public import Erdos699.EightOrd0162Real42
public import Erdos699.EightOrd0162Real46
public import Erdos699.EightOrd0162Real48
public import Erdos699.EightOrd0162Real49
public import Erdos699.EightOrd0162Real52
public import Erdos699.EightOrd0162Real53
public import Erdos699.EightOrd0162Real55
public import Erdos699.EightOrd0162Rank23s2Rank
public import Erdos699.EightOrd0162Rank23s5Rank
public import Erdos699.EightOrd0162Rank23s42Rank
public import Erdos699.EightOrd0162Rank23s46Rank
public import Erdos699.EightOrd0162Rank25s48Rank
public import Erdos699.EightOrd0162Rank23s49Rank
public import Erdos699.EightOrd0162Rank23s52Rank
public import Erdos699.EightOrd0162Rank25s53Rank
public import Erdos699.EightOrd0162Rank25s55Rank

/-!
# Simultaneous determinant price bounds for the 0162 exclusion
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint

theorem proved_prices {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Prices (levels n) :=
  ⟨price2 Ord0162Rank23s2Floor.uniform_rank hin,
   price5 Ord0162Rank23s5Floor.uniform_rank hin,
   price42 Ord0162Rank23s42Floor.uniform_rank hin,
   price46 Ord0162Rank23s46Floor.uniform_rank hin,
   price48 Ord0162Rank25s48Floor.uniform_rank hin,
   price49 Ord0162Rank23s49Floor.uniform_rank hin,
   price52 Ord0162Rank23s52Floor.uniform_rank hin,
   price53 Ord0162Rank25s53Floor.uniform_rank hin,
   price55 Ord0162Rank25s55Floor.uniform_rank hin⟩

end Erdos699.Peaks.Eight.Ord0162
