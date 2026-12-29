module

public import Erdos699.JetParallel
public import Erdos699.JetBoundary
import Mathlib.Algebra.MvPolynomial.Nilpotent
import all Erdos699.JetCeiling

/-!
# Coupling quadratic degree estimates to the parallel-line test

In either coordinate direction, three saturated lines give a linear
identity among their first moments. When neither direction has a triple,
at least four of the eight axis bounds have one unit of slack.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Moments

open MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000

def index (v : Bool) : Fin 4 → Fin 12 :=
  if v then ![0,4,7,9] else ![1,3,6,8]

def cross (v : Bool) : Fin 36 → ℕ := if v then y else x
def size (m : Fin 36 → ℕ) (l : Fin 12) := ∑ i, hit l i * m i
def mom (v : Bool) (k : Fin 4) (i : Fin 36) := hit (index v k) i * cross v i
def value (v : Bool) (m : Fin 36 → ℕ) (k : Fin 4) := ∑ i, mom v k i * m i

/-- The identity is stated without subtraction on the moments. -/
def Compatible (d : ℕ) (m : Fin 36 → ℕ) : Prop :=
  ∀ (v : Bool) (r s t : Fin 4), r < s → s < t →
    size m (index v r) = d → size m (index v s) = d → size m (index v t) = d →
    (t.val-r.val) * value v m s =
      (t.val-s.val) * value v m r + (s.val-r.val) * value v m t


/-- This condition is necessary for actual irreducible factors in
characteristic zero, regardless of the genus estimate. -/
theorem compatible_of_irreducible {K : Type} [Field K] [CharZero K] (F : Plane K)
    (hir : Irreducible F) (d : ℕ) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (m : Fin 36 → ℕ) (hm : ∀ i, F ∈ pointIdeal (points K i) ^ m i) :
    Compatible d m := by
  intro v
  let j : Fin 2 := if v then 0 else 1
  let k : Fin 2 := if v then 1 else 0
  have hjk : j ≠ k := by unfold j k; cases v <;> decide
  have hpt (i : Fin 36) : points K i k = (cross v i : K) := by unfold k; cases v <;> rfl
  have hinc : ∀ (v : Bool) (c : Fin 4) (i : Fin 36),
      hit (index v c) i = if (if v then x i else y i) = c.val then 1 else 0 := by
    decide +kernel
  obtain ⟨A,B,C,h⟩ := parallel_moments j k hjk 0 F d hd.le (by omega)
    (points K) (points_injective K) m hm
  have hval (c : Fin 4) (hc : size m (index v c) = d) :
      (value v m c : K) * A = B + (c.val : K) * C ∧ A ≠ 0 := by
    let s := Finset.univ.filter (fun i ↦ (if v then x i else y i) = c.val)
    have hi (i) (hi : i ∈ s) : points K i j = 0 * points K i k + (c.val : K) := by
      rw [zero_mul, zero_add, ← (Finset.mem_filter.mp hi).2]
      unfold j
      cases v <;> rfl
    have hs : ∑ i ∈ s, m i = d := by
      simpa only [s, Finset.sum_filter, size, hinc, ite_mul, one_mul, zero_mul] using hc
    obtain ⟨he,hz⟩ := h c.val s hi hs
    constructor
    · have hh : value v m c = ∑ i ∈ s, m i * cross v i := by
        simp only [value, mom, hinc, s, Finset.sum_filter, ite_mul, one_mul, zero_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.mul_comm (cross v i)]
      simpa only [hh, Nat.cast_sum, Nat.cast_mul, hpt] using he
    · intro ha
      obtain ⟨G,heq⟩ := hz ha
      rcases hir.isUnit_or_isUnit heq with hl | hg
      · have hu := (isUnit_iff_totalDegree_of_isReduced.mp hl).2
        rw [graphLine_degree _ _ hjk] at hu
        exact Nat.one_ne_zero hu
      · have hu := (isUnit_iff_totalDegree_of_isReduced.mp hg).2
        rw [heq, totalDegree_mul_of_isDomain (graphLine_ne_zero _ _ hjk _ _) hg.ne_zero,
          graphLine_degree _ _ hjk, hu] at hd
        omega
  intro r s t hrs hst hr hs ht
  apply Nat.cast_injective (R := K)
  apply mul_right_cancel₀ (hval r hr).2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Fin.le_def.mp hrs.le),
    Nat.cast_sub (Fin.le_def.mp hst.le), Nat.cast_sub (Fin.le_def.mp (hrs.trans hst).le)]
  rw [add_mul, mul_assoc, mul_assoc, mul_assoc, (hval r hr).1, (hval s hs).1, (hval t ht).1]
  ring

/-- Either the eight lines save at least four units, or all three
line sizes in one of the four triples on some axis are maximal. -/
def Spaced (d : ℕ) (m : Fin 36 → ℕ) (v : Bool) : Prop :=
  size m (index v 0) + size m (index v 1) + size m (index v 2) +
    size m (index v 3) + 2 ≤ 4 * d

def bend (v : Bool) (r s t : Fin 4) (m : Fin 36 → ℕ) : Prop :=
  (t.val-r.val) * value v m s =
    (t.val-s.val) * value v m r + (s.val-r.val) * value v m t

theorem split (d : ℕ) (m : Fin 36 → ℕ) (h : Compatible d m)
    (hl : ∀ l, size m l ≤ d) (v : Bool) :
    Spaced d m v ∨ bend v 0 1 2 m ∨ bend v 1 2 3 m ∨
      bend v 0 1 3 m ∨ bend v 0 2 3 m := by
  by_cases hs : Spaced d m v
  · exact .inl hs
  have h0 := hl (index v 0)
  have h1 := hl (index v 1)
  have h2 := hl (index v 2)
  have h3 := hl (index v 3)
  unfold Spaced at hs
  right
  by_cases e0 : size m (index v 0) = d
  · by_cases e1 : size m (index v 1) = d
    · by_cases e2 : size m (index v 2) = d
      · exact .inl (h v 0 1 2 (by decide) (by decide) e0 e1 e2)
      · exact .inr (.inr (.inl (h v 0 1 3 (by decide) (by decide) e0 e1 (by omega))))
    · exact .inr (.inr (.inr (h v 0 2 3 (by decide) (by decide) e0 (by omega) (by omega))))
  · exact .inr (.inl (h v 1 2 3 (by decide) (by decide) (by omega) (by omega) (by omega)))

def fee (a : Fin 12 → ℕ) (i : Fin 36) := ∑ l, a l * hit l i

private theorem price (b L R : Fin 36 → ℕ) (S d p q C U : ℕ) (m : Fin 36 → ℕ)
    (hc : (∑ i, cost (p * b i + L i - R i) q) = C ∧ 0 < q)
    (hc' : C + q * ((d-1)*(d-2)) + U < p * (S*d+1) + ∑ i, L i * m i)
    (hu : (∑ i, R i * m i) ≤ U)
    (hg : (∑ i, m i * (m i - 1)) ≤ (d-1)*(d-2))
    (he : S*d < ∑ i, b i * m i) : False := by
  have hb (i) : p * (b i * m i) + L i * m i ≤ cost (p * b i + L i - R i) q +
      q * (m i * (m i - 1)) + R i * m i := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    refine le_trans ?_ (Nat.add_le_add_right (point_cost _ q (m i) hc.2) _)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc.1] at hs
  have h := hs.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left q hg) C) hu)
  exact (Nat.not_le_of_lt (h.trans_lt hc')) (Nat.add_le_add_right (Nat.mul_le_mul_left p he) _)

def leftTerm (v : Bool) (r s t : Fin 4) (z : ℕ) (i : Fin 36) :=
  z * ((t.val-s.val) * mom v r i + (s.val-r.val) * mom v t i)

def rightTerm (v : Bool) (r s t : Fin 4) (z : ℕ) (a : Fin 12 → ℕ) (i : Fin 36) :=
  fee a i + z * ((t.val-r.val) * mom v s i)

def ProofAt (b : Fin 36 → ℕ) (S lo hi : ℕ) (P : ℕ → (Fin 36 → ℕ) → Prop) : Prop :=
  ∀ (d : ℕ) (m : Fin 36 → ℕ), lo ≤ d → d ≤ hi →
    (∑ i, m i * (m i - 1)) ≤ (d-1)*(d-2) →
    S*d < (∑ i, b i * m i) → (∀ l, size m l ≤ d) → P d m → False

private theorem moment_price (b : Fin 36 → ℕ) (S lo hi : ℕ) (v : Bool) (r s t : Fin 4)
    (p q z C A : ℕ) (a : Fin 12 → ℕ)
    (hc : (∑ i, cost (p*b i + leftTerm v r s t z i - rightTerm v r s t z a i) q) = C ∧
      0 < q ∧ ∑ l, a l = A)
    (ht : ∀ u : Fin (hi+1), lo ≤ u.val →
      C + q*((u.val-1)*(u.val-2)) + A*u.val < p*(S*u.val+1)) :
    ProofAt b S lo hi (fun _ ↦ bend v r s t) := by
  intro d m hlo hhi hg he hl hb
  refine price b (leftTerm v r s t z) (rightTerm v r s t z a) S d p q C
    (A*d + ∑ i, leftTerm v r s t z i * m i) m ⟨hc.1,hc.2.1⟩ ?_ ?_ hg he
  · rw [← Nat.add_assoc]
    exact Nat.add_lt_add_right (ht ⟨d,by omega⟩ hlo) _
  · have ha := charge_lines a d m hl
    rw [hc.2.2] at ha
    simp only [leftTerm, rightTerm, Nat.add_mul, Nat.mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    unfold bend value at hb
    rw [hb]
    exact Nat.add_le_add_right ha _

def axial (g : ℕ) : Fin 12 → ℕ := ![g,g,0,g,g,0,g,g,g,g,0,0]

private theorem slack_price (b : Fin 36 → ℕ) (S lo hi p q g C A : ℕ) (a : Fin 12 → ℕ)
    (hc : (∑ i, cost (p*b i - fee (fun l ↦ a l + axial g l) i) q) = C ∧
      0 < q ∧ (∑ l, a l) + 8*g = A)
    (ht : ∀ u : Fin (hi+1), lo ≤ u.val →
      C + q*((u.val-1)*(u.val-2)) + A*u.val < p*(S*u.val+1) + 4*g) :
    ProofAt b S lo hi (fun d m ↦ Spaced d m true ∧ Spaced d m false) := by
  intro d m hlo hhi hg he hl hs
  let R := fee (fun l ↦ a l + axial g l)
  have hfee : (∑ i, R i * m i) + 4*g ≤ A*d := by
    have ha := charge_lines a d m hl
    have hb : (∑ l, axial g l * size m l) + 4*g ≤ 8*g*d := by
      have aux (f : Fin 12 → ℕ) (h1 : f 0 + f 4 + f 7 + f 9 + 2 ≤ 4*d)
          (h2 : f 1 + f 3 + f 6 + f 8 + 2 ≤ 4*d) :
          (∑ l, axial g l * f l) + 4*g ≤ 8*g*d := by
        simp [Fin.sum_univ_succ, axial]
        linarith only [Nat.mul_le_mul_left g h1, Nat.mul_le_mul_left g h2]
      exact aux (size m) hs.1 hs.2
    rw [← hc.2.2, Nat.add_mul]
    have hsum : (∑ i, R i * m i) =
        (∑ i, fee a i * m i) + ∑ l, axial g l * size m l := by
      simp only [R, fee, Nat.add_mul, Finset.sum_add_distrib, size, Finset.sum_mul,
        Finset.mul_sum, Nat.mul_assoc]
      rw [Finset.sum_comm (f := fun i l ↦ axial g l * (hit l i * m i))]
    rw [hsum, Nat.add_assoc]
    exact Nat.add_le_add ha hb
  refine price b (fun _ ↦ 0) R S d p q C (∑ i, R i * m i) m
    (by simpa only [Nat.add_zero] using And.intro hc.1 hc.2.1) ?_ le_rfl hg he
  simp only [zero_mul, Finset.sum_const_zero, Nat.add_zero]
  have h := ht ⟨d,by omega⟩ hlo
  change C + q*((d-1)*(d-2)) + A*d < p*(S*d+1) + 4*g at h
  omega

theorem interval (b : Fin 36 → ℕ) (S lo hi : ℕ)
    (hs : ProofAt b S lo hi (fun d m ↦ Spaced d m true ∧ Spaced d m false))
    (hv : ∀ v, ProofAt b S lo hi (fun _ ↦ bend v 0 1 2) ∧
      ProofAt b S lo hi (fun _ ↦ bend v 1 2 3) ∧
      ProofAt b S lo hi (fun _ ↦ bend v 0 1 3) ∧
      ProofAt b S lo hi (fun _ ↦ bend v 0 2 3)) :
    ProofAt b S lo hi Compatible := by
  intro d m hlo hhi hg he hl hm
  have both (v : Bool) : Spaced d m v := by
    obtain ⟨ha,hb,hc,hd⟩ := hv v
    rcases split d m hm hl v with h|h|h|h|h
    · exact h
    · exact (ha d m hlo hhi hg he hl h).elim
    · exact (hb d m hlo hhi hg he hl h).elim
    · exact (hc d m hlo hhi hg he hl h).elim
    · exact (hd d m hlo hhi hg he hl h).elim
  exact hs d m hlo hhi hg he hl ⟨both true,both false⟩

end Erdos699.JetCover.Grid.Moments
