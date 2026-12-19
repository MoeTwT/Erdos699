module

public import Erdos699.RowCheck

/-!
# Restricting divisor pairs to two residue classes

If X divides C and X is r modulo M, with r a unit, then C/X is
C times the inverse of r modulo M. Either X or C/X is at most the
square root of C. Powers of M may first be removed from C.
-/

@[expose] public section
namespace Erdos699.Row

def strip (C M : ℕ) := C / C.gcd (M^50)

def side (C t M r : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range (C.sqrt/M+1)).all fun k =>
    let d := r+M*k
    if d ∣ C then test (d+t) && test (C/d+t) else true

def paired (X t M r inv : ℕ) (test : ℕ → Bool) : Bool :=
  let C := strip X M
  decide (0 < C ∧ r.Coprime M ∧ r*inv%M = 1) &&
    side C t M r test && side C t M (C*inv%M) test

private theorem side_sound {C t M r d : ℕ} {test : ℕ → Bool}
    (hm : d%M = r) (hu : d*d ≤ C) (hd : d ∣ C)
    (h : side C t M r test = true) : test (d+t) = true ∧ test (C/d+t) = true := by
  simp only [side,List.all_eq_true,List.mem_range] at h
  have hq : d/M ≤ C.sqrt/M := Nat.div_le_div_right (Nat.le_sqrt.mpr hu)
  have h0 := h (d/M) (by omega)
  rw [← hm, Nat.mod_add_div] at h0
  simpa only [ite_eq_left hd,Bool.and_eq_true] using h0

theorem paired_sound {X n t M r inv : ℕ} {test : ℕ → Bool} (ht : t < n)
    (hm : (n-t)%M = r) (hd : n-t ∣ X)
    (h : paired X t M r inv test = true) : test n = true := by
  let C := strip X M
  simp only [paired,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : (n-t).Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm]
    exact h.1.1.2.1
  have hd' : n-t ∣ C := by
    have hc' := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right X (M^50)) (hc.pow_right 50)
    apply hc'.dvd_of_dvd_mul_left
    unfold C strip
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  obtain ⟨d,he⟩ := hd'
  have hp : 0 < C := h.1.1.1
  have hdp := Nat.pos_of_mul_pos_left (he ▸ hp : 0 < (n-t)*d)
  rcases le_total (n-t) d with h1 | h1
  · have hs := side_sound hm ((Nat.mul_le_mul_left _ h1).trans_eq he.symm) ⟨d,he⟩ h.1.2
    rw [Nat.sub_add_cancel ht.le] at hs
    exact hs.1
  · have hr : d%M = C*inv%M := by
      have hi : (n-t)*inv%M = 1 := by
        rw [Nat.mul_mod,hm,Nat.mul_mod_mod]
        exact h.1.1.2.2
      rw [he,mul_right_comm,Nat.mul_mod ((n-t)*inv),hi,one_mul,Nat.mod_mod]
    have hs := side_sound hr ((Nat.mul_le_mul_right _ h1).trans_eq he.symm)
      ⟨n-t,he.trans (Nat.mul_comm _ _)⟩ h.2
    have hu := hs.2
    rw [he,Nat.mul_div_cancel _ hdp,Nat.sub_add_cancel ht.le] at hu
    exact hu

end Erdos699.Row
