module

public import Erdos699.SevenFloorBands
import all Erdos699.SevenFloorSweep

/-!
# Removing the largest frequencies on coarse intervals

Each omitted negative term costs at most its weight. Only the difference
of the two omitted slopes needs to be evaluated at the interval endpoints.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Bands
open Sweep

set_option maxHeartbeats 1800000

def exactRates (L : List Term) : Bool :=
  L.all fun e => 0 < e.b && (e.w * e.a / e.b)*e.b == e.w * e.a

def rate (L : List Term) := (L.map fun e => e.w*e.a/e.b).sum

private theorem bound {L : List Term} {N q : ℕ} (hq : 0 < q) (h : exactRates L = true) :
    q*floors L N q ≤ rate L*N ∧ rate L*N ≤ q*(floors L N q + (L.map Term.w).sum) := by
  induction L with
  | nil => simp [floors, rate]
  | cons e L ih =>
    simp only [exactRates, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hl,hr⟩ := ih h.2
    have hb := h.1.1
    have he : e.w*e.a/e.b*N*e.b = e.w*(e.a*N) := by
      rw [Nat.mul_right_comm _ N e.b, h.1.2, Nat.mul_assoc]
    have lo : q*(e.w*val e N q) ≤ e.w*e.a/e.b*N := by
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [he]
      calc
        _ = e.w*(e.a*N/(e.b*q)*(e.b*q)) := by unfold val; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have hi : e.w*e.a/e.b*N ≤ q*(e.w*val e N q + e.w) := by
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [he]
      calc
        _ ≤ e.w*(e.b*q*(e.a*N/(e.b*q)+1)) :=
          Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.mul_pos hb hq)).le
        _ = _ := by unfold val; rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add,
          Nat.add_mul]; congr 1 <;> ac_rfl
    change q * (e.w*val e N q + floors L N q) ≤ (e.w*e.a/e.b + rate L)*N ∧
      (e.w*e.a/e.b + rate L)*N ≤ q*(e.w*val e N q + floors L N q + (e.w + (L.map Term.w).sum))
    rw [Nat.mul_add, Nat.add_mul, Nat.add_add_add_comm (e.w*val e N q) (floors L N q),
      Nat.mul_add q (_ + e.w)]
    exact ⟨Nat.add_le_add lo hl, Nat.add_le_add hi hr⟩

def reduced (P B : List Term) (j k : ℕ) :=
  (⟨1,1,rate (P.take j) - rate (B.take k)⟩ : Term) :: P.drop j

private theorem reduced_eq (P B : List Term) (j k t : ℕ) :
    floors (reduced P B j k) t 1 =
      (rate (P.take j) - rate (B.take k))*t + floors (P.drop j) t 1 := by
  simp [reduced, floors]

private theorem all_eq (P : List Term) (j N q : ℕ) :
    floors P N q = floors (P.take j) N q + floors (P.drop j) N q := by
  conv => lhs; rw [← List.take_append_drop j P]
  simp [floors]

theorem prune {P B : List Term} {C : List Tail} {l h u s t j k : ℕ}
    (hu : 0 < u) (h₁ : l = s*u) (h₂ : h = t*u)
    (hp : exactRates (P.take j) = true) (hb : exactRates (B.take k) = true)
    (hw : ∀ i : ℕ, s ≤ i → i < t →
      floors (reduced P B j k) ((i+1)*u) 1 + ((B.take k).map Term.w).sum ≤
        floors (reduced B P k j) (i*u) 1 + costs C (i*u) 1) : Band P B C 0 l h := by
  subst l h
  intro N q hq h₁ h₂
  let i := N/(u*q)
  have hd := Nat.mul_pos hu hq
  rw [Nat.mul_assoc] at h₁ h₂
  have hc := hw i ((Nat.le_div_iff_mul_le hd).mpr h₁) ((Nat.div_lt_iff_lt_mul hd).mpr h₂)
  rw [reduced_eq, reduced_eq] at hc
  have hlow : i*u*q ≤ N := by rw [Nat.mul_assoc]; exact Nat.div_mul_le_self _ _
  have hhigh : N ≤ (i+1)*u*q := by
    rw [Nat.mul_assoc, Nat.mul_comm (i+1)]
    exact (Nat.lt_mul_div_succ _ hd).le
  have hP : floors (P.drop j) N q ≤ floors (P.drop j) ((i+1)*u) 1 :=
    monotone_floors fun e _ => monotone_val hq (by decide) (by simpa using hhigh) e
  have hB : floors (B.drop k) (i*u) 1 ≤ floors (B.drop k) N q :=
    monotone_floors fun e _ => monotone_val (by decide) hq (by simpa using hlow) e
  have hC : costs C (i*u) 1 ≤ costs C N q :=
    monotone_costs (by decide) (by simpa using hlow) C
  have h₃ := (bound (N:=N) hq hp).1
  have h₄ := (bound (N:=N) hq hb).2
  have h₅ := Nat.mul_le_mul_left (rate (P.take j) - rate (B.take k)) hhigh
  have h₆ := Nat.mul_le_mul_left (rate (B.take k) - rate (P.take j)) hlow
  rw [← Nat.mul_assoc, Nat.mul_comm _ q] at h₆
  rw [← Nat.mul_assoc, Nat.mul_comm _ q] at h₅
  have he : rate (P.take j)*N + (rate (B.take k) - rate (P.take j))*N =
      rate (B.take k)*N + (rate (P.take j) - rate (B.take k))*N := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  have h₇ := Nat.mul_le_mul_left q hc
  have h₈ := Nat.mul_le_mul_left q hP
  have h₉ := Nat.mul_le_mul_left q hB
  have h₁₀ := Nat.mul_le_mul_left q hC
  rw [all_eq P j, all_eq B k, Nat.add_zero]
  apply Nat.le_of_mul_le_mul_left _ hq
  simp only [Nat.mul_add] at h₄ h₇ ⊢
  omega

end Erdos699.Seven.Analytic.Bands
