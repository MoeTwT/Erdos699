module

public import Erdos699.EightTangentSelect
public import Erdos699.EightSoloPrimeStrongDefs

/-! # One strong mark must retain a large uncovered product -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual Solo Conic025
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

def unhit (n j t s : ℕ) (V : Field) : Finset ℕ :=
  (cellSet n j t s).filter (fun p => ¬hits V n j p t s (depth n 8 p) (depth n 8 p))

theorem cell_prime {n j p t s : ℕ} (h : p ∈ cellSet n j t s) :
    p.Prime ∧ 8 < p ∧ slot n p = t ∧ j % top n 8 p = s := by
  obtain ⟨h1,hs⟩ := mem_filter.mp h
  obtain ⟨h2,ht⟩ := mem_filter.mp h1
  obtain ⟨h3,hp⟩ := mem_filter.mp h2
  exact ⟨Nat.prime_of_mem_primeFactors h3,hp,ht,hs⟩

theorem mass_dvd_gcd (n j t s : ℕ) (V : Field) :
    cellMass n j t s V ∣ Nat.gcd (n-t) (j-s) :=
  cell_product_dvd n j t s V (cellSet n j t s)
    (fun _ h => (cell_prime h).1) (fun _ h => (cell_prime h).2.2)

theorem mass_dvd_unhit (n j t s : ℕ) (V : Field) :
    cellMass n j t s V ∣ ∏ p ∈ unhit n j t s V, top n 8 p :=
  cell_product_dvd_unhit n j t s V (cellSet n j t s)

variable {n j t s : ℕ}

theorem unhit_bound (h : resists n j t s) {v w : Dir} (hv : small v) (hw : small w) :
    n^89841 < (∏ p ∈ unhit n j t s (pair v w), top n 8 p)^44000000 := by
  apply (h v w hv hw).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd _ (mass_dvd_unhit n j t s _)
  apply prod_pos
  intro p hp
  exact pow_pos (cell_prime (mem_filter.mp hp).1).1.pos _

theorem exists_missed (hn : 0 < n) (h : resists n j t s) {v w : Dir}
    (hv : small v) (hw : small w) : (unhit n j t s (pair v w)).Nonempty := by
  by_contra he
  have hl := unhit_bound h hv hw
  rw [not_nonempty_iff_eq_empty.mp he,prod_empty,one_pow] at hl
  exact hl.not_ge (Nat.one_le_pow _ _ hn)

theorem mark_of_missed (hn : t < n) (ht : t < 8) (hs : s ≤ t)
    {V : Field} {p : ℕ} (hp : p ∈ unhit n j t s V) : s ∈ marks n j t := by
  obtain ⟨hc,hm⟩ := mem_filter.mp hp
  obtain ⟨hpr,h8,hr,hj⟩ := cell_prime hc
  have he : depth n 8 p ≠ 0 := fun hz => hm (Or.inl hz)
  have hd : p ∣ top n 8 p := dvd_pow_self _ he
  have hx : top n 8 p ∣ n-t := hr ▸ slot_dvd n p
  refine mem_image.mpr ⟨p,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd.trans hx,by omega⟩,h8.le⟩,?_⟩
  rw [← Nat.mod_mod_of_dvd j hd,hj,Nat.mod_eq_of_lt (by omega : s < p)]

theorem mass_strict (hn : 0 < n) (h : resists n j t s) {v w : Dir}
    (hv : small v) (hw : small w) : n^2041 < cellMass n j t s (pair v w)^1000000 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 44 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right hn (by decide : 2041*44 ≤ 89841)).trans_lt (h v w hv hw)

theorem strong_cell (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ t ≠ 5 ∧ s ∈ strongMarks n j t ∧ resists n j t s := by
  obtain ⟨t,s,ht,hs,hw,h⟩ := resistant_cell hij hj hbad hr
  have ht5 : t ≠ 5 := by
    rintro rfl
    exact (by decide +kernel : ¬0 < orders 5 / 3) hw
  have hn : 0 < n := by omega
  have hv : small (1,0) := by unfold small; decide
  obtain ⟨p,hp⟩ := exists_missed hn h hv hv
  refine ⟨t,s,ht,hs,ht5,mem_filter.mpr ⟨mark_of_missed (by omega) ht hs hp,?_⟩,h⟩
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n-t))
    (mass_dvd_gcd n j t s (pair (1,0) (1,0)))
  exact (Nat.pow_le_pow_right hn (by decide : 1997 ≤ 2041)).trans_lt
    ((mass_strict hn h hv hv).trans_le (Nat.pow_le_pow_left hle _))

end Erdos699.Peaks.Eight.Quint.Pencil
