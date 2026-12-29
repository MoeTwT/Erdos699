module

public import Erdos699.JetDegree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Reading a finite-field jet from a natural-number evaluation

At a nonnegative integral centre all Taylor coefficients of a polynomial
over the naturals are nonnegative. Their sum bounds every base digit.
-/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem digit {α : Type} (S : Finset α) (c u : α → ℕ) (z : α)
    (hz : z ∈ S) (hw : ∀ w, u w = u z → w = z) (B : ℕ)
    (hc : ∑ w ∈ S, c w < B) :
    (∑ w ∈ S, c w * B ^ u w) / B ^ u z % B = c z := by
  classical
  have hB : 0 < B := (Nat.zero_le _).trans_lt hc
  have hz' := (single_le_sum (f:=c) (fun i _ => Nat.zero_le _) hz).trans_lt hc
  let U := S.filter fun w => u w < u z
  let V := S.filter fun w => ¬u w < u z
  have hlo : ∑ w ∈ U, c w * B ^ u w < B ^ u z := by
    by_cases h : u z = 0
    · simp [U,h]
    calc
      _ ≤ ∑ w ∈ U, c w * B ^ (u z - 1) := by
        refine sum_le_sum fun w hmem => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB ?_)
        have := (mem_filter.mp hmem).2
        omega
      _ = (∑ w ∈ U, c w) * B ^ (u z - 1) := by rw [sum_mul]
      _ < B * B ^ (u z - 1) := by
        apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hB _)
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans_lt hc
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hhi : ∑ w ∈ V, c w * B ^ u w =
      B ^ u z * ∑ w ∈ V, c w * B ^ (u w - u z) := by
    rw [mul_sum]
    refine sum_congr rfl fun w hmem => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (le_of_not_gt (mem_filter.mp hmem).2)]
  have hv : z ∈ V := mem_filter.mpr ⟨hz,lt_irrefl _⟩
  have hrest : B ∣ ∑ w ∈ V.erase z, c w * B ^ (u w - u z) := by
    refine dvd_sum fun w hmem => dvd_mul_of_dvd_right (dvd_pow_self _ ?_) _
    have ⟨hne,hv'⟩ := mem_erase.mp hmem
    have hn := (mem_filter.mp hv').2
    have ht : u w ≠ u z := mt (hw w) hne
    omega
  rw [← sum_filter_add_sum_filter_not S (fun w => u w < u z)]
  change ((∑ w ∈ U, c w * B ^ u w) + (∑ w ∈ V, c w * B ^ u w)) / B ^ u z % B = _
  rw [hhi, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt hlo,
    zero_add, ← add_sum_erase V _ hv, Nat.sub_self, pow_zero, mul_one]
  obtain ⟨a,ha⟩ := hrest
  rw [ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz']

abbrev NatPlane := MvPolynomial (Fin 2) ℕ
abbrev Exponent := Fin 2 →₀ ℕ

noncomputable def natShift (x : Fin 2 → ℕ) : NatPlane →+* NatPlane :=
  eval₂Hom C fun i => X i + C (x i)

private theorem shift_eval (x v : Fin 2 → ℕ) (F : NatPlane) :
    eval v (natShift x F) = eval (fun i => v i + x i) F := by
  have he : (eval v).comp (natShift x) = eval (fun i => v i+x i) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_) <;> simp [natShift]
  exact DFunLike.congr_fun he F

noncomputable def modulo (p : ℕ) : NatPlane →+* MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Nat.castRingHom (ZMod p))

private theorem shift_map (p : ℕ) [Fact p.Prime] (x : Fin 2 → ℕ) (F : NatPlane) :
    translate (fun i => (x i : ZMod p)) (modulo p F) = modulo p (natShift x F) := by
  change aeval (fun i => (X i : Plane (ZMod p)) + C (x i : ZMod p)) _ = _
  have he : ((aeval (fun i => (X i : Plane (ZMod p)) +
      C (x i : ZMod p))).toRingHom.comp (modulo p)) = (modulo p).comp (natShift x) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_) <;>
      simp [modulo, natShift]
  exact DFunLike.congr_fun he F

private def pos (r : ℕ) (e : Exponent) := r * (e 0 + e 1) + e 1

private theorem pos_bound {r : ℕ} {e : Exponent} :
    pos r e < r * r ↔ e 0 + e 1 < r := by
  unfold pos
  constructor
  · intro h
    by_contra! he
    have := Nat.mul_le_mul_left r he
    omega
  · intro h
    have := Nat.mul_le_mul_left r (show e 0 + e 1 + 1 ≤ r by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

private theorem pos_unique {r : ℕ} {e : Exponent} (he : e 0 + e 1 < r)
    (f : Exponent) (h : pos r f = pos r e) : f = e := by
  have hf := pos_bound.mp (h.trans_lt (pos_bound.mpr he))
  unfold pos at h
  have hu : f 0 + f 1 = e 0 + e 1 := by
    rcases lt_trichotomy (f 0+f 1) (e 0+e 1) with h'|h'|h'
    · have := Nat.mul_le_mul_left r (show f 0 + f 1 + 1 ≤ e 0 + e 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · exact h'
    · have := Nat.mul_le_mul_left r (show e 0 + e 1 + 1 ≤ f 0 + f 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  rw [hu] at h
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega

def testDigits (p h r A : ℕ) : Bool :=
  (List.range (r*r)).all fun i =>
    (((A >>> (h*i)) &&& (2^h-1)) % p) == 0

private theorem coeff_zero (p h r : ℕ) (F : NatPlane)
    (hb : eval (fun _ => 1) F < 2^h)
    (ht : testDigits p h r (eval ![2^(h*r), 2^(h*(r+1))] F) = true)
    (e : Exponent) (he : e.degree < r) : (F.coeff e : ZMod p) = 0 := by
  rw [degree_two] at he
  by_cases hz : e ∈ F.support
  · rw [eval_eq'] at hb ht
    simp only [one_pow, prod_const_one, mul_one] at hb
    have heval (u : Exponent) :
        (∏ i, (![2^(h*r), 2^(h*(r+1))] : Fin 2 → ℕ) i ^ u i) = (2^h)^pos r u := by
      rw [Fin.prod_univ_two]
      change (2^(h*r))^u 0 * (2^(h*(r+1)))^u 1 = _
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      unfold pos
      ring
    simp only [heval, testDigits, List.all_eq_true, beq_iff_eq] at ht
    have hs := ht (pos r e) (List.mem_range.mpr (pos_bound.mpr he))
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul,
      digit _ _ _ e hz (pos_unique he) _ hb] at hs
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hs)
  · simp [notMem_support_iff.mp hz]

theorem testDigits_sound {p h r : ℕ} [Fact p.Prime] (F : NatPlane) (x : Fin 2 → ℕ)
    (hb : eval (fun i => 1 + x i) F < 2^h)
    (ht : testDigits p h r (eval (fun i =>
      (![2^(h*r), 2^(h*(r+1))] : Fin 2 → ℕ) i + x i) F) = true) :
    modulo p F ∈ pointIdeal (fun i => (x i : ZMod p)) ^ r := by
  let v := fun i => (x i : ZMod p)
  have hc (e : Exponent) (he : e.degree < r) :
      (translate v (modulo p F)).coeff e = 0 := by
    rw [shift_map, modulo, coeff_map]
    exact coeff_zero p h r (natShift x F) (by rwa [shift_eval]) (by rwa [shift_eval]) e he
  have hc' := (mem_pow_idealOfVars_iff' r (translate v (modulo p F))).mpr hc
  rw [← map_pointIdeal, ← Ideal.map_pow] at hc'
  obtain ⟨G,hG,he⟩ := (Ideal.mem_map_iff_of_surjective
    (translate v : Plane (ZMod p) →+* Plane (ZMod p)) (translate v).surjective).mp hc'
  exact (translate v).injective (show translate v G = translate v (modulo p F) from he) ▸ hG

end Erdos699.JetCover.LineReduction
