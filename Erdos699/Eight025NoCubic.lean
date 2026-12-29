module

public import Erdos699.Eight025SmallCubicZero
public import Erdos699.Eight025RichOrder
public import Erdos699.Eight025SmallGrid
public import Erdos699.Eight025CubicAbsurd

/-!
# No small nonzero cubic can vanish at a counterexample

The polynomial can be chosen independently of the configuration.
Large gcds force nine roots of this polynomial. By uniqueness the
normalized interpolant also vanishes at the candidate. It has a
smaller height, sufficient to recover the root on row one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2000000

theorem no_small_cubic {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (P : SmallPoly)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hbound : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^150) :
    P.val n j ≠ 0 := by
  intro h0
  obtain ⟨t,u,v,w,A,B,C,e,f,ho,ha,hb,hc,hef,hf,he',hf'⟩ := rich_order hij hj hbad hr
  have h8 : t < 8 ∧ u < 8 ∧ v < 8 ∧ w < 8 := by unfold ordering at ho; omega
  have root {r s : ℕ} (hl : r < 8) (hs : s ≤ r) (hb' : 2^150 < Nat.gcd (n-r) (j-s)) :
      P.val r s = 0 := P.grid_zero hij hj hbound h0 hl hs hb'
  have row {r : ℕ} {T : Tri} (hr : r < 8) (h : Rich n j r T) :
      ∀ i ∈ ({T.a,T.b,T.c} : Finset ℕ), P.val r i = 0 := by
    intro i hi
    obtain ⟨⟨_,_,_⟩,_,_,_⟩ := h
    simp only [mem_insert,mem_singleton] at hi
    apply root hr (by omega)
    rcases hi with rfl|rfl|rfl <;> omega
  have hg : C.a ≤ v := hc.1.1.le.trans (hc.1.2.1.le.trans hc.1.2.2)
  have htr {X Y : ℤ} (hz : P.val X Y = 0) : F t u v w A B e f C.a X Y = 0 :=
    SmallPoly.transfer ho ha.1 hb.1 hef (row h8.1 ha) (row h8.2.1 hb)
    (root h8.2.2.2 (hef.le.trans hf) he') (root h8.2.2.2 hf hf') (root h8.2.2.1 hg hc.2.1) hne hz
  have hn := htr h0
  have hnorm {r s : ℕ} (hl : r < 8) (hs : s ≤ r) (hb' : 2^64 < Nat.gcd (n-r) (j-s)) :
      F t u v w A B e f C.a r s = 0 := cubic_root hij hj ho ha.1 hb.1 hef hf hg hn hl hs hb'
  obtain ⟨z,hz,hz'⟩ := gcd_one hij hj hbad hr
  refine impossible ho ha.1 hb.1 hc.1 hef hf hg hij hj hn
    (hnorm (by decide : 0 < 8) (by decide : 0 ≤ 0) (gcd_zero hij hj hbad hr))
    ⟨z,hz,hnorm (by decide) hz hz'⟩ (fun x hx => htr (row h8.2.2.1 hc x hx)) ?_
  intro i hi
  obtain ⟨_,_,_,_⟩ := ha
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> omega

theorem large_grid_value {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (P : SmallPoly)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (h0 : P.val n j = 0) :
    ∃ t : ℕ, t < 8 ∧ ∃ s : ℕ, s ≤ t ∧ 2^150 < (P.val t s).natAbs := by
  by_contra! h
  exact no_small_cubic hij hj hbad hr P hne h h0

end Erdos699.Peaks.Eight.Cubic025
