module

public import Erdos699.EightProductCore

/-!
# Capped inequalities for the shared position of 5 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product01221022.Part1
open Slots Nine Nine.Combine Fourteen ProductBound

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut18 : Row := ⟨⟨1,1,0,0⟩, ⟨880113,677165,0,0⟩, 1557278⟩

theorem bound18 {n : ℕ} (hn : Facts n 5 7) : cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 880113 + min (low 9 1000000 n 3) 677165 < 1557278 :=
    pair_cap (u:=880112) (v:=677164) (p:=2) (q:=3) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut19 : Row := ⟨⟨1,1,0,0⟩, ⟨939111,547592,0,0⟩, 1486703⟩

theorem bound19 {n : ℕ} (hn : Facts n 5 7) : cut19.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 939111 + min (low 9 1000000 n 3) 547592 < 1486703 :=
    pair_cap (u:=939110) (v:=547591) (p:=2) (q:=3) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut19, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut20 : Row := ⟨⟨1,0,0,1⟩, ⟨933111,0,0,664959⟩, 1598070⟩

theorem bound20 {n : ℕ} (hn : Facts n 5 7) : cut20.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 933111 + min (low 9 1000000 n 7) 664959 < 1598070 :=
    pair_cap (u:=933110) (v:=664958) (p:=2) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut20, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut21 : Row := ⟨⟨0,1,0,1⟩, ⟨0,886000,0,906061⟩, 1792061⟩

theorem bound21 {n : ℕ} (hn : Facts n 5 7) : cut21.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 886000 + min (low 9 1000000 n 7) 906061 < 1792061 :=
    pair_cap (u:=885999) (v:=906060) (p:=3) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut21, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

end Erdos699.Peaks.Eight.Product01221022.Part1
