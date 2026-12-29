module

public import Erdos699.Eight025CubicForce
public import Erdos699.Eight025Rich
public import Erdos699.Eight025CubicOrigin

/-!
# The forced cubic passes through the entire specified grid
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2000000

theorem cubic_grid_paid {n j t u v w : ℕ} {A B C : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Supported n j t A) (hb : Supported n j u B) (hc : Rich n j v C)
    (hw : Conic025.Paid n j w) :
    ∃ e f g : ℕ, e < f ∧ f ≤ w ∧ g ≤ v ∧ F t u v w A B e f g n j = 0 ∧
      F t u v w A B e f g 0 0 = 0 ∧
      (∃ z : ℕ, z ≤ 1 ∧ F t u v w A B e f g 1 z = 0) ∧
      (∀ x ∈ ({C.a,C.b,C.c} : Finset ℕ), F t u v w A B e f g v x = 0) ∧
      (∀ x ∈ ({A.a,A.b,A.c} : Finset ℕ), 2^100 < Nat.gcd (n-t) (j-x)) := by
  have h8 : v < 8 ∧ v ∈ ({3,4,6,7} : Finset ℕ) := by
    unfold ordering at ho
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨e,f,hef,hf,hpay⟩ := hw
  obtain ⟨g,hg,_,hd⟩ := Conic025.thick_other hij hj hbad h8.1 (Conic025.free hr h8.2) (Nat.zero_le _)
  obtain ⟨hC,hCa,hCb,hCc⟩ := hc
  unfold Tri.good at hC
  have hn := cubic_force_paid hij hj ho ha hb hef hf hpay hg hd
  have hroot (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : 2^64 < Nat.gcd (n-r) (j-s)) :
      F t u v w A B e f g r s = 0 :=
    cubic_root hij hj ho ha.1 hb.1 hef hf hg hn hr hs h
  obtain ⟨z,hz,hz'⟩ := gcd_one hij hj hbad hr
  refine ⟨e,f,g,hef,hf,hg,hn,hroot 0 0 (by decide) (by decide) (gcd_zero hij hj hbad hr),
    ⟨z,hz,hroot 1 z (by decide) hz hz'⟩,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    exact hroot v x h8.1 (by omega) (by rcases hx with rfl|rfl|rfl <;> omega)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  obtain ⟨_,hAa,hAb,hAc,_⟩ := ha
  rcases hx with rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Cubic025
