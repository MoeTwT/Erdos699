module

public import Erdos699.EightExactRowProduct

/-! # Removing a common divisor from a triangular block of binomial coefficients

All entries in the block have a common divisor determined by its apex
and the falling factorial of its initial row. After division, Pascal's
rule and a two-by-two minor identity remain exact over the naturals.
-/

@[expose] public section
namespace Erdos699.PascalBlock
set_option Elab.async false
set_option maxHeartbeats 2400000

def raw (n j k a : ℕ) : ℕ := (n-k).choose (j-a)
def seed (n i j : ℕ) : ℕ := Nat.gcd (n.choose j) (n.descFactorial i)
def scale (n i j : ℕ) : ℕ := n.choose j / seed n i j
def entry (n i j k a : ℕ) : ℕ := raw n j k a / scale n i j

theorem seed_dvd (n i j : ℕ) :
    seed n i j ∣ i.factorial * Nat.gcd (n.choose i) (n.choose j) := by
  rw [← Nat.gcd_mul_left, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)

private theorem raw_step {n j k a : ℕ} (hn : j ≤ n) (hk : k < j) (ha : a ≤ k) :
    (n-k) * raw n j (k+1) (a+1) = (j-a) * raw n j k a := by
  have h := Nat.add_one_mul_choose_eq (n-(k+1)) (j-(a+1))
  rw [show n-(k+1)+1 = n-k by omega, show j-(a+1)+1 = j-a by omega, Nat.mul_comm _ (j-a)] at h
  exact h

private theorem raw_dvd {n j k a : ℕ} (hn : j ≤ n) (hk : k ≤ j) (ha : a ≤ k) :
    n.choose j ∣ n.descFactorial k * raw n j k a := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by omega
    simp [this, raw]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.mul_comm (n-k), Nat.mul_assoc]
    cases a with
    | zero =>
      have h := Nat.choose_mul_succ_eq (n-(k+1)) j
      rw [show n-(k+1)+1 = n-k by omega, Nat.mul_comm _ (n-k)] at h
      change n.choose j ∣ n.descFactorial k * ((n-k) * (n-(k+1)).choose j)
      rw [h, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (ih (by omega) (by omega : 0 ≤ k)) _
    | succ a =>
      rw [raw_step hn (by omega) (by omega), Nat.mul_left_comm]
      exact dvd_mul_of_dvd_right (ih (by omega) (by omega : a ≤ k)) _

variable {n i j k a b : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2)

theorem scale_pos (i : ℕ) (hn : j ≤ n) : 0 < scale n i j := by
  exact Nat.div_pos (Nat.le_of_dvd (Nat.choose_pos hn) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hn))

include hij hj in
theorem scale_dvd (hk : k ≤ i) (ha : a ≤ k) : scale n i j ∣ raw n j k a := by
  have hg := Nat.gcd_pos_of_pos_left (n.descFactorial i) (Nat.choose_pos (by omega : j ≤ n))
  have hki : n.descFactorial k ∣ n.descFactorial i := by
    clear hij hg
    induction i, hk using Nat.le_induction with
    | base => exact dvd_refl _
    | succ i _ ih =>
      rw [Nat.descFactorial_succ]
      exact dvd_mul_of_dvd_right ih _
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact (raw_dvd (by omega) (hk.trans hij) ha).trans (Nat.mul_dvd_mul_right hki _)

include hij hj

theorem recover (hk : k ≤ i) (ha : a ≤ k) :
    scale n i j * entry n i j k a = raw n j k a :=
  Nat.mul_div_cancel' (scale_dvd hij hj hk ha)

theorem apex : entry n i j 0 0 = seed n i j := by
  apply Nat.eq_of_mul_eq_mul_left (scale_pos i (by omega : j ≤ n))
  rw [recover hij hj (by omega) (by omega)]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left (n.choose j) (n.descFactorial i))).symm

theorem positive (hk : k ≤ i) (ha : a ≤ k) : 0 < entry n i j k a := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := recover hij hj hk ha
  rw [h, Nat.mul_zero] at he
  exact (Nat.choose_ne_zero (by omega : j-a ≤ n-k)) he.symm

theorem descend (hk : k < i) (ha : a ≤ k) :
    entry n i j k a = entry n i j (k+1) a + entry n i j (k+1) (a+1) := by
  apply Nat.eq_of_mul_eq_mul_left (scale_pos i (by omega : j ≤ n))
  rw [Nat.mul_add, recover hij hj hk.le ha, recover hij hj hk (by omega : a ≤ k+1),
    recover hij hj hk (by omega : a+1 ≤ k+1)]
  have he := Nat.choose_succ_succ' (n-(k+1)) (j-(a+1))
  rw [show n-(k+1)+1 = n-k by omega, show j-(a+1)+1 = j-a by omega, Nat.add_comm] at he
  exact he

theorem step (hk : k < i) (ha : a ≤ k) :
    (n-k) * entry n i j (k+1) (a+1) = (j-a) * entry n i j k a := by
  apply Nat.eq_of_mul_eq_mul_left (scale_pos i (by omega : j ≤ n))
  rw [Nat.mul_left_comm, recover hij hj hk (by omega : a+1 ≤ k+1),
    Nat.mul_left_comm (scale n i j), recover hij hj hk.le ha]
  exact raw_step (by omega) (by omega) ha

theorem minor (hk : k < i) (hab : a < b) (hb : b ≤ k) :
    (n-k) * (entry n i j (k+1) (a+1) * entry n i j (k+1) b) =
      (n-k) * (entry n i j (k+1) a * entry n i j (k+1) (b+1)) +
      (b-a) * entry n i j k a * entry n i j k b := by
  have ha := hab.le.trans hb
  apply Nat.add_right_cancel (m := (n-k) * (entry n i j (k+1) (a+1) * entry n i j (k+1) (b+1)))
  calc
    _ = (n-k) * entry n i j (k+1) (a+1) * entry n i j k b := by
      rw [descend hij hj hk hb]; ring
    _ = (j-b) * entry n i j k b * entry n i j k a +
          (b-a) * entry n i j k a * entry n i j k b := by
      rw [step hij hj hk ha, show j-a = j-b+(b-a) by omega]; ring
    _ = _ := by
      rw [← step hij hj hk hb, descend hij hj hk ha]; ring

theorem minor_dvd (hk : k < i) (hab : a < b) (hb : b ≤ k) :
    n-k ∣ (b-a) * entry n i j k a * entry n i j k b := by
  apply (Nat.dvd_add_iff_right (dvd_mul_right (n-k)
    (entry n i j (k+1) a * entry n i j (k+1) (b+1)))).mpr
  rw [← minor hij hj hk hab hb]
  exact dvd_mul_right _ _

theorem dvd_apex {p : ℕ} (hk : k ≤ i) (hrow : ∀ a ≤ k, p ∣ entry n i j k a) :
    p ∣ seed n i j := by
  induction k with
  | zero =>
    rw [← apex hij hj]
    exact hrow 0 le_rfl
  | succ k ih =>
    apply ih (by omega)
    intro a ha
    rw [descend hij hj hk ha]
    exact dvd_add (hrow a (by omega)) (hrow (a+1) (by omega))

theorem row_exception {p : ℕ} (hp : p.Prime) (hpk : k < p) (hk : k < i)
    (hd : p ∣ n-k) (hu : ¬p ∣ seed n i j) (ha : a ≤ k) :
    p ∣ entry n i j k a ↔ ¬p ∣ j-a := by
  have force (b : ℕ) (hb : b ≤ k) (h : ¬p ∣ j-b) : p ∣ entry n i j k b :=
    (hp.dvd_mul.mp ((step hij hj hk hb) ▸
      (dvd_mul_of_dvd_left hd (entry n i j (k+1) (b+1))) :
      p ∣ (j-b) * entry n i j k b)).resolve_left h
  refine ⟨fun h hja => hu (dvd_apex hij hj hk.le ?_), force a ha⟩
  intro b hb
  by_cases he : a = b
  · exact he ▸ h
  apply force b hb
  intro hjb
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have := Nat.le_of_dvd (by omega : 0 < j-a-(j-b)) (Nat.dvd_sub hja hjb)
    omega
  have := Nat.le_of_dvd (by omega : 0 < j-b-(j-a)) (Nat.dvd_sub hjb hja)
  omega

theorem complement {A : ℕ} (hk : k < i) (ha : a ≤ k) (hd : A ∣ n-k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ A → k < p ∧ ¬p ∣ seed n i j) :
    Nat.gcd A (entry n i j k a) * Nat.gcd A (j-a) = A := by
  have ht : A ∣ (j-a) * entry n i j k a := by
    rw [← step hij hj hk ha]
    exact dvd_mul_of_dvd_left hd _
  apply Nat.dvd_antisymm
  · have hc : Nat.Coprime (Nat.gcd A (entry n i j k a)) (Nat.gcd A (j-a)) := by
      apply Nat.coprime_of_dvd
      intro p hp h1 h2
      have hA := h1.trans (Nat.gcd_dvd_left _ _)
      obtain ⟨hpk,hu⟩ := hs p hp hA
      exact (row_exception hij hj hp hpk hk (hA.trans hd) hu ha).mp
        (h1.trans (Nat.gcd_dvd_right _ _)) (h2.trans (Nat.gcd_dvd_right _ _))
    exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by rw [Nat.mul_comm]; exact ht)

end Erdos699.PascalBlock
