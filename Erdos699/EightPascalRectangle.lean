module

public import Erdos699.EightPascalTransfer
public import Erdos699.EightAligned

/-! # Two regions of divisibility for primitive Pascal entries

A grid point (t,s) contributes to position (k,a) when either both its
coordinates (s,t-s) are strictly inside the rectangle (a,k-a), or its
row is at least k and one coordinate is strictly inside. This accounts
for factors from earlier as well as later rows.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Peaks.Eight Peaks.Eight.Residual Finset
set_option Elab.async false
set_option maxHeartbeats 2300000

def forced (k a t s : ℕ) : Prop :=
  (s < a ∧ t-s < k-a) ∨ (k ≤ t ∧ (s < a ∨ t-s < k-a))

variable {n i j k a t s A : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)

private theorem no_two {x u v p : ℕ} (hx : i ≤ x) (hu : u < i) (hv : v < i)
    (hp : i ≤ p) (h₁ : p ∣ x-u) (h₂ : p ∣ x-v) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < x-u-(x-v)) (Nat.dvd_sub h₁ h₂)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0 < x-v-(x-u)) (Nat.dvd_sub h₂ h₁)
  omega

include hij hj

theorem left_transfer (hk : k < i) (ha : a ≤ k) :
    common n j k * prim n i j (k+1) a = (n-j-(k-a)) * prim n i j k a := by
  apply Nat.add_right_cancel (m := (j-a) * prim n i j k a)
  calc
    _ = common n j k * (prim n i j (k+1) a + prim n i j (k+1) (a+1)) := by
      rw [Nat.mul_add, primitive_transfer hij hj hk ha]
    _ = (n-k) * prim n i j k a := by
      rw [← prim_descend hij hj hk ha, ← Nat.mul_assoc, common_times_loss hij hj hk]
    _ = _ := by rw [← Nat.add_mul, show n-j-(k-a)+(j-a) = n-k by omega]

theorem forced_dvd (ht : t < i) (hs : s ≤ t) (hA : A ∣ n-t) (hB : A ∣ j-s)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ A → i ≤ p)
    (hk : k ≤ i) (ha : a ≤ k) (hf : forced k a t s) : A ∣ prim n i j k a := by
  have hc (u : ℕ) (hu : u < i) (hne : t ≠ u) : Nat.Coprime A (common n j u) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpc
    exact hne (no_two (by omega : i ≤ n) ht hu (hlarge p hp hpa)
      (hpa.trans hA) (hpc.trans (common_dvd _ _ _)))
  induction k generalizing a with
  | zero => unfold forced at hf; omega
  | succ k ih =>
    unfold forced at hf
    have ht' : t ≠ k := by omega
    apply (hc k hk ht').dvd_of_dvd_mul_left
    by_cases hsa : s < a
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [primitive_transfer hij hj hk (by omega : b ≤ k)]
      by_cases he : s = b
      · subst b
        exact dvd_mul_of_dvd_left hB _
      exact dvd_mul_of_dvd_right (ih (by omega : k ≤ i) (by omega) (by unfold forced; omega)) _
    rw [left_transfer hij hj hk (by omega : a ≤ k)]
    by_cases he : t-s = k-a
    · rw [show n-j-(k-a) = n-t-(j-s) by omega]
      exact dvd_mul_of_dvd_left (Nat.dvd_sub hA hB) _
    exact dvd_mul_of_dvd_right (ih (by omega : k ≤ i) (by omega) (by unfold forced; omega)) _

omit hij hj in
private theorem combine {X : ℕ} {V : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ}
    (h : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Nat.Coprime (f u) (f v))
    (hd : ∀ u ∈ V, f u ∣ X) : (∏ u ∈ V, f u) ∣ X := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert u V hu ih =>
    have hsub := subset_insert u V
    have hi := mem_insert_self u V
    rw [prod_insert hu]
    have hc : Nat.Coprime (f u) (∏ v ∈ V, f v) := by
      apply Nat.Coprime.prod_right
      intro v hv
      exact h u hi v (hsub hv) (fun e => hu (e.symm ▸ hv))
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ hi)
      (ih (fun v hv w hw => h v (hsub hv) w (hsub hw)) (fun v hv => hd _ (hsub hv)))

theorem forced_product {V : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ}
    (hk : k ≤ i) (ha : a ≤ k)
    (hV : ∀ u ∈ V, u.1 < i ∧ u.2 ≤ u.1 ∧ forced k a u.1 u.2)
    (hA : ∀ u ∈ V, f u ∣ n-u.1) (hB : ∀ u ∈ V, f u ∣ j-u.2)
    (hlarge : ∀ u ∈ V, ∀ p : ℕ, p.Prime → p ∣ f u → i ≤ p) :
    (∏ u ∈ V, f u) ∣ prim n i j k a := by
  apply combine
  · intro u hu v hv hne
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    obtain ⟨h₁,h₂,_⟩ := hV u hu
    obtain ⟨h₃,h₄,_⟩ := hV v hv
    have hpi := hlarge u hu p hp hpu
    apply hne
    exact Prod.ext (no_two (by omega : i ≤ n) h₁ h₃ hpi (hpu.trans (hA u hu))
      (hpv.trans (hA v hv))) (no_two hij (h₂.trans_lt h₁) (h₄.trans_lt h₃) hpi
      (hpu.trans (hB u hu)) (hpv.trans (hB v hv)))
  intro u hu
  obtain ⟨ht,hs,hf⟩ := hV u hu
  exact forced_dvd hij hj ht hs (hA u hu) (hB u hu) (hlarge u hu) hk ha hf

omit hij hj in
theorem forced_product_eight (hi : 8 < j) (hn : j ≤ n/2) (hk : k ≤ 8) (ha : a ≤ k)
    {V : Finset (ℕ × ℕ)}
    (hV : ∀ u ∈ V, u.1 < 8 ∧ u.2 ≤ u.1 ∧ forced k a u.1 u.2) :
    (∏ u ∈ V, Nat.gcd (n-u.1) (Aligned.part n j u.2)) ∣ prim n 8 j k a := by
  apply forced_product hi.le hn hk ha hV (fun _ _ => Nat.gcd_dvd_left _ _)
    (fun _ _ => (Nat.gcd_dvd_right _ _).trans (Aligned.part_dvd _ _ _))
  intro u hu p hp hpd
  obtain ⟨ht,hs,_⟩ := hV u hu
  exact Aligned.large_only (by omega : u.2 < j) (by omega : j ≤ n) hp
    (hpd.trans (Nat.gcd_dvd_right _ _))

end Erdos699.PascalBlock
