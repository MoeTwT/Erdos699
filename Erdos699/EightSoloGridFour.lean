module

public import Erdos699.EightJointModular
import all Erdos699.EightJointEscape

/-!
# A four-factor projection bound for a single failing column

Keeping one power of the row in the allowed loss improves the exponent
from 71910 to 1071910. The generic projection applies whenever 7c < 4m.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j M m c : ℕ}

theorem high_four (h : Fails n j) (hM : M^1000000 ≤ n^1071910) :
    M*(16*n)^4 < ∏ p ∈ primes n, top n 8 p := by
  have hij := h.1
  have hj := h.2.1
  have hn : 0 < n := by omega
  let D := max 1 (M/n)
  have hD : D^1000000 ≤ n^71910 := by
    unfold D
    rcases le_total 1 (M/n) with h1|h1
    · rw [max_eq_right h1]
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 1000000)
      rw [← mul_pow, ← pow_add]
      exact (Nat.pow_le_pow_left (Nat.div_mul_le_self M n) _).trans hM
    rw [max_eq_left h1,one_pow]
    exact Nat.one_le_pow _ _ hn
  have he : M ≤ D*(16*n) := calc
    M ≤ (M/n+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _) |>.le
    _ ≤ D*16*n := Nat.mul_le_mul_right n (by unfold D; omega)
    _ = _ := Nat.mul_assoc _ _ _
  refine lt_of_le_of_lt ?_ (LineCover.high_with hij hj h.2.2 hD)
  rw [pow_succ' _ 4, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ he

theorem escape_four {x : ℕ} (h : Fails n j) (hx : Allowed n x)
    (hx' : x+8 ≤ n) (hm : 2 ≤ m) (hc : 1 ≤ c) (hc' : 7*c < 4*m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^1071910) (b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (c*(n%p)-x%p ≡ b [MOD m]) := by
  let f := fun i => projectionValue n x c - projectLabel c (b%m+m*i)
  have hp : 0 < ∏ i ∈ range 4, f i := prod_pos fun _ _ => (bounds hx' hc _).1
  have hu : (∏ i ∈ range 4, f i) ≤ (16*n)^4 :=
    (prod_le_pow_card (range 4) f _ (fun _ _ => (bounds hx' hc _).2)).trans_eq (by rw [card_range])
  by_contra! hall
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ M * ∏ i ∈ range 4, f i := by
    apply all_dvd
    intro p hpr
    by_cases hpm : top n 8 p ∣ M
    · exact dvd_mul_of_dvd_left hpm _
    apply dvd_mul_of_dvd_right
    obtain ⟨ht,_,hn,_,_⟩ := point h.1 h.2.1 h.2.2 hpr
    obtain ⟨hr,hdx⟩ := hx.2 p hpr
    let z := c*(n%p) - x%p
    have hz : z%m = b%m := hall p hpr hpm
    have hl : z < 4*m := by
      have ht' := Nat.mul_le_mul_left c (show n%p ≤ 7 by omega)
      rw [Nat.mul_comm c 7] at ht'
      unfold z
      omega
    have hi : z/m ∈ range 4 := mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hl)
    apply dvd_trans _ (dvd_prod_of_mem f hi)
    unfold f
    rw [← hz,Nat.mod_add_div]
    exact proj_dvd hx' hc ht hr hn hdx
  exact (high_four h hM).not_ge
    ((Nat.le_of_dvd (Nat.mul_pos hM0 hp) hd).trans (Nat.mul_le_mul_left _ hu))

theorem outside_four (R : ℕ → Prop) [DecidablePred R]
    (he : ∀ M : ℕ, 0 < M → M^1000000 ≤ n^1071910 →
      ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ R p) :
    n^1071910 < (∏ p ∈ (primes n).filter (fun p => ¬ R p), top n 8 p)^1000000 := by
  by_contra! h
  have hp : 0 < ∏ p ∈ (primes n).filter (fun p => ¬ R p), top n 8 p :=
    prod_pos fun _ hq => pow_pos (PairMass.mem (mem_filter.mp hq).1).1.pos _
  obtain ⟨p,hpr,hd,hr⟩ := he _ hp h
  exact hd (dvd_prod_of_mem (top n 8) (mem_filter.mpr ⟨hpr,hr⟩))

theorem vertical_escape (h : Fails n j) (hm : 2 ≤ m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^1071910) (b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (n%p ≡ b [MOD m]) := by
  have hj := h.1
  have hn := h.2.1
  have hx : Allowed n 0 := ⟨Nat.zero_le _, by intro p hp; simp⟩
  obtain ⟨p,hp,hd,hv⟩ := escape_four h hx (by omega) hm (c:=1) le_rfl (by omega) hM0 hM b
  exact ⟨p,hp,hd,by simpa only [one_mul, Nat.zero_mod, Nat.sub_zero] using hv⟩

theorem vertical_mass (h : Fails n j) (hm : 2 ≤ m) (b : ℕ) :
    n^1071910 < (∏ p ∈ (primes n).filter (fun p => ¬ (n%p ≡ b [MOD m])),
      top n 8 p)^1000000 :=
  outside_four (fun p => n%p ≡ b [MOD m])
    (fun _ hM0 hM => vertical_escape h hm hM0 hM b)

end Erdos699.Peaks.Eight.JointForm.SoloGrid
