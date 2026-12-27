module

public import Erdos699.EightProductCore

/-!
# Capped inequalities for the shared position of 3 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0121.Part1
open Slots Nine Nine.Combine Fourteen ProductBound

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut18 : Row := ⟨⟨1,0,0,1⟩, ⟨734081,0,0,696630⟩, 1430711⟩

theorem bound18 {n : ℕ} (hn : Facts n 3 7) : cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 734081 + min (low 9 1000000 n 7) 696630 < 1430711 :=
    pair_cap (u:=734080) (v:=696629) (p:=2) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut19 : Row := ⟨⟨1,1,0,0⟩, ⟨902613,617534,0,0⟩, 1520147⟩

theorem bound19 {n : ℕ} (hn : Facts n 3 7) : cut19.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 902613 + min (low 9 1000000 n 3) 617534 < 1520147 :=
    pair_cap (u:=902612) (v:=617533) (p:=2) (q:=3) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut19, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut20 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,787613,682980⟩, 1470593⟩

theorem bound20 {n : ℕ} (hn : Facts n 3 7) : cut20.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 787613 + min (low 9 1000000 n 7) 682980 < 1470593 :=
    pair_cap (u:=787612) (v:=682979) (p:=5) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut20, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

end Erdos699.Peaks.Eight.Product0121.Part1
