module

public import Erdos699.EightSoloGridFour

/-!
# Four lines suffice for every modular line on the digit triangle

A normalized slope where 7c ≥ 4m must have 2c = m+1 with m = 3, 5 or 7.
The following lists certify the four-line cover on these three small
triangles. The modulus, row, column and prime powers in the conclusion
are unrestricted.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid
open Finset Slots PairMass LineCover

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

variable {n j M m c : ℕ}

private def covers3 : Fin 3 → List Line := ![
  [((3,3),(4,2)), ((0,0),(2,1)), ((3,0),(4,2)), ((7,2),(7,5))],
  [((4,0),(5,2)), ((1,0),(3,1)), ((4,3),(5,2)), ((2,2),(5,5))],
  [((4,4),(5,3)), ((4,1),(5,3)), ((1,1),(3,2)), ((2,0),(5,0))]]

private def covers5 : Fin 5 → List Line := ![
  [((0,0),(2,1)), ((5,0),(6,3)), ((5,5),(6,3))],
  [((2,2),(4,3)), ((3,0),(5,1)), ((5,1),(6,4))],
  [((1,0),(3,1)), ((4,4),(5,2)), ((5,2),(6,5))],
  [((1,1),(3,2)), ((4,0),(5,3)), ((6,1),(6,6))],
  [((3,3),(5,4)), ((5,4),(6,2)), ((2,0),(4,1))]]

private def covers7 : Fin 7 → List Line := ![
  [((0,0),(2,1)), ((7,0),(7,7))],
  [((2,2),(4,3)), ((5,0),(7,1))],
  [((3,0),(5,1)), ((4,4),(6,5))],
  [((1,0),(3,1)), ((3,1),(6,6))],
  [((1,1),(3,2)), ((5,3),(6,0))],
  [((3,3),(5,4)), ((4,0),(6,1))],
  [((2,0),(4,1)), ((5,5),(7,6))]]

private abbrev Cert (m c : ℕ) (L : Fin m → List Line) :=
  ∀ b : Fin m, (L b).length ≤ 4 ∧ (∀ l ∈ L b, valid l) ∧
    ∀ t s : Fin 8, s.val ≤ t.val → s.val % m = (c*t.val+b.val) % m →
      1 ≤ (L b).countP (hit t.val s.val)

private theorem cert3 : Cert 3 2 covers3 := by decide +kernel
private theorem cert5 : Cert 5 3 covers5 := by decide +kernel
private theorem cert7 : Cert 7 4 covers7 := by decide +kernel

private theorem exceptional (hm : 2 ≤ m) (hc : 2*c ≤ m+1) (hs : 4*m ≤ 7*c) :
    ∃ L : Fin m → List Line, Cert m c L := by
  have he : m = 3 ∧ c = 2 ∨ m = 5 ∧ c = 3 ∨ m = 7 ∧ c = 4 := by omega
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨covers3,cert3⟩
  · exact ⟨covers5,cert5⟩
  exact ⟨covers7,cert7⟩

private theorem exceptional_escape (h : Fails n j) (hm : 2 ≤ m)
    (hc : 2*c ≤ m+1) (hs : 4*m ≤ 7*c)
    (hp0 : 0 < M) (hM : M^1000000 ≤ n^1071910) (a b : ℕ) (ha : c ≡ a [MOD m]) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (j%p ≡ a*(n%p)+b [MOD m]) := by
  obtain ⟨L,hL⟩ := exceptional hm hc hs
  let d : Fin m := ⟨b%m, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hl,hv,hh⟩ := hL d
  have hij := h.1
  have hj := h.2.1
  have hi := (incidence_bound hij hj h.2.2 hv).trans
    (Nat.pow_le_pow_right (by omega : 0 < 16*n) hl)
  by_contra! hall
  apply (high_four h hM).not_ge
  let f := fun p => (top n 8 p)^((L d).countP (hit (n%p) (j%p)))
  have hp : 0 < ∏ p ∈ primes n, f p :=
    prod_pos (fun p hp => pow_pos (pow_pos (PairMass.mem hp).1.pos _) _)
  refine le_trans (Nat.le_of_dvd (Nat.mul_pos hp0 hp) ?_) (Nat.mul_le_mul_left _ hi)
  apply all_dvd
  intro p hpr
  by_cases hn : top n 8 p ∣ M
  · exact dvd_mul_of_dvd_left hn _
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (dvd_prod_of_mem f hpr)
  obtain ⟨ht,_,_,_,_⟩ := point hij hj h.2.2 hpr
  have hjp := ((both h).1.2 p hpr).1
  have he := (hall p hpr hn).trans ((ha.symm.mul_right (n%p)).add (Nat.mod_modEq b m).symm)
  exact dvd_pow_self _ (Nat.ne_of_gt (hh ⟨n%p,ht⟩ ⟨j%p,by omega⟩ hjp he))

theorem modular_escape (h : Fails n j) (hm : 2 ≤ m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^1071910) (a b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (j%p ≡ a*(n%p)+b [MOD m]) := by
  have hj := h.1
  have hn := h.2.1
  rcases slope_cases hm a with ⟨c,hc,hc',ha⟩|⟨c,hc,hc',ha⟩
  · rcases lt_or_ge (7*c) (4*m) with hs|hs
    · obtain ⟨p,hp,hd,hv⟩ := escape_four h (both h).1 (by omega) hm hc hs hM0 hM (m-b%m)
      exact ⟨p,hp,hd,fun hr => hv (slope_direct hm hc ha (((both h).1.2 p hp).1) hr)⟩
    exact exceptional_escape h hm hc' hs hM0 hM a b ha
  rcases lt_or_ge (7*c) (4*m) with hs|hs
  · obtain ⟨p,hp,hd,hv⟩ := escape_four h (both h).2 (by omega) hm hc hs hM0 hM b
    exact ⟨p,hp,hd,fun hr => hv (slope_reflected hc ha (point hj hn h.2.2 hp).2.1 hr)⟩
  have he : c+c ≡ 1 [MOD m] := by
    rw [show c+c = m+1 by omega]
    exact Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
  exact exceptional_escape h hm hc' hs hM0 hM a b (Nat.ModEq.add_left_cancel' c (he.trans ha.symm))

theorem modular_mass (h : Fails n j) (hm : 2 ≤ m) (a b : ℕ) :
    n^1071910 < (∏ p ∈ (primes n).filter (fun p => ¬ (j%p ≡ a*(n%p)+b [MOD m])),
      top n 8 p)^1000000 :=
  outside_four (fun p => j%p ≡ a*(n%p)+b [MOD m])
    (fun _ hM0 hM => modular_escape h hm hM0 hM a b)

end Erdos699.Peaks.Eight.JointForm.SoloGrid
