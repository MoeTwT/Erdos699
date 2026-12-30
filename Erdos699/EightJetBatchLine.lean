module

public import Erdos699.EightJetBatchKernel
import all Erdos699.EightJetWitness
import all Erdos699.EightJetDigits

/-! # Packed verification for exceptional powers of an arbitrary line schedule -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 3200000

def digitValue (p : ℕ) (E : Evaluation) (a b r u v : ℕ) : ℕ :=
  let h := (E 0 0 a b).log2 + 1
  let z := E (h*r) (h*(r+1)) a b
  ((z >>> (h*(r*(u+v)+v))) &&& (2^h-1)) % p

theorem digitValue_spec (p : ℕ) [Fact p.Prime] (F : NatPlane) (E : Evaluation)
    (hE : ∀ u v a b, E u v a b = eval ![2^u+a,2^v+b] F) (a b r : ℕ) (e : Exponent)
    (he : e.degree < r) :
    (digitValue p E a b r (e 0) (e 1) : ZMod p) =
      (translate ![(a:ZMod p),(b:ZMod p)] (modulo p F)).coeff e := by
  let x : Fin 2 → ℕ := ![a,b]
  let h := (E 0 0 a b).log2 + 1
  let A := natShift x F
  have hx : ![(a:ZMod p),(b:ZMod p)] = fun i => (x i : ZMod p) := by
    funext i
    fin_cases i <;> rfl
  have hbound : eval (fun _ => 1) A < 2^h := by
    have hb : E 0 0 a b < 2^h := Nat.lt_log2_self
    rw [hE] at hb
    dsimp only [A]
    rw [shift_eval,show (fun i => 1 + x i) = (![2^0+a,2^0+b] : Fin 2 → ℕ) by
      funext i;fin_cases i <;> rfl]
    exact hb
  have hval : E (h*r) (h*(r+1)) a b = eval ![2^(h*r),2^(h*(r+1))] A := by
    dsimp only [A]
    rw [hE,shift_eval,show (![2^(h*r)+a,2^(h*(r+1))+b] : Fin 2 → ℕ) =
      (fun i => (![2^(h*r),2^(h*(r+1))] : Fin 2 → ℕ) i + x i) by
        funext i; fin_cases i <;> rfl]
  rw [hx,shift_map,modulo,coeff_map]
  change (((((E (h*r) (h*(r+1)) a b >>> (h * pos r e)) &&& (2^h-1)) % p : ℕ)) : ZMod p) =
    (A.coeff e : ZMod p)
  rw [ZMod.natCast_mod,hval,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul (2:ℕ) h (pos r e)]
  rw [degree_two] at he
  rw [eval_eq'] at hbound ⊢
  simp only [one_pow,prod_const_one,mul_one] at hbound
  have hp (z : Exponent) :
      (∏ i, (![2^(h*r), 2^(h*(r+1))] : Fin 2 → ℕ) i ^ z i) = (2^h)^pos r z := by
    rw [Fin.prod_univ_two]
    change (2^(h*r))^z 0 * (2^(h*(r+1)))^z 1 = _
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    unfold pos
    ring
  simp only [hp]
  rw [read_sum _ _ (pos r) _ _ hbound,sum_eq_single e]
  · simp
  · intro z _ hne
    exact ite_eq_right (mt (pos_unique he z) hne)
  · intro h
    simp [notMem_support_iff.mp h]

variable {p n r d i q : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup} {ls : List ℕ}

theorem fast_line (hv : validate p n r W = true) (m : Table)
    (h : (fits d m && verify p n r W S m (digitValue p (witnessEval p ls i q []))) = true) :
    expr p ls i q ∈ represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  obtain ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp h
  have ht := verify_sound hv _ _ (digitValue_spec p _ _ (witness_eq p ls i q [])) hc
  rw [witness_mod] at ht
  simp only [polyTable,List.length_nil,range_zero,sum_empty,sub_zero] at ht
  exact ⟨polyTable p m,fits_sound hd,ht⟩

end Erdos699.JetCover.LineReduction.Batch
