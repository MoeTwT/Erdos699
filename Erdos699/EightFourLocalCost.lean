module

public import Erdos699.EightFourLocalHankel
public import Erdos699.EightFourLocalLoss
public import Erdos699.EightFourLocalDen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Denominator cost for order 2061

Only bounds on the polynomial functional are needed here. All three
valuations belong to one fixed nonzero rational minor. Their proportions
can be chosen independently, as required by the integer price bound.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Six2061
set_option maxHeartbeats 1600000

variable {R A B E a b d : ℕ} {D P : ℚ[X]}
  {col : Fin (432*R) ↪ Fin (432*R+2)}

theorem cost_two (hR : 0 < R) (ha : budget R a ≤ (A:ℝ)*log 2) {s t : ℕ}
    (hs : s=5155*R) (ht : t=4845*R)
    (hw : ∀ u v : ℕ, Bound 2 (min ((A:ℤ) + 3*(1-(s:ℤ)+u)) (1-(t:ℤ)+v))
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (432*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 2:ℝ)*log 2 ≤ volume R * lossTwo a x := by
  subst s t
  have h := signed_two hR ha (hankel_two hw hn)
  have hz : 0 ≤ volume R * lossTwo a 0 := by
    apply mul_nonneg (by unfold volume; positivity)
    have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
    unfold lossTwo
    linarith only [h₂]
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=2) (by decide)
    ((hankel D P (432*R)).submatrix id col).det (F:=fun x => volume R * lossTwo a x) hz
    (by simpa only [Nat.cast_ofNat] using h)

theorem cost_three (hR : 0 < R) (hb : budget R b ≤ (B:ℝ)*log 3) {s : ℕ}
    (hs : s=4969*R)
    (hw : ∀ u v : ℕ, Bound 3 (min ((B:ℤ) + 2*(1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (432*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 3:ℝ)*log 3 ≤ volume R * lossThree b x := by
  subst s
  have h := signed_three hR hb (hankel_single (p:=3) (e:=2) (A:=B) (s:=4969*R)
    (by simpa only [Nat.cast_ofNat] using hw) hn)
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=3) (by decide)
    ((hankel D P (432*R)).submatrix id col).det (F:=fun x => volume R * lossThree b x)
    (by simp [lossThree]) (by simpa only [Nat.cast_ofNat] using h)

theorem cost_seven (hR : 0 < R) (hd : budget R d ≤ (E:ℝ)*log 7) {s : ℕ}
    (hs : s=4908*R)
    (hw : ∀ u v : ℕ, Bound 7 (min ((E:ℤ) + (1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (432*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 7:ℝ)*log 7 ≤ volume R * lossSeven d x := by
  subst s
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := signed_seven hR hd (hankel_single (p:=7) (e:=1) (A:=E) (s:=4908*R)
    (by simpa only [Nat.cast_one, one_mul] using hw) hn)
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=7) (by decide)
    ((hankel D P (432*R)).submatrix id col).det (F:=fun x => volume R * lossSeven d x)
    (by simp [lossSeven]) (by simpa only [Nat.cast_ofNat] using h)

theorem denominator_loss {n : ℕ} {m : Fin 4 → ℕ}
    (hR : 0 < R) (h₀ : m 0 = 2516*R) (h₁ : m 1 = 2392*R)
    (h₂ : m 2 = 2639*R) (h₃ : m 3 = 2453*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (ha : budget R a ≤ (A:ℝ)*log 2) (hb : budget R b ≤ (B:ℝ)*log 3)
    (hd : budget R d ≤ (E:ℝ)*log 7)
    (hw₂ : ∀ u v : ℕ, Bound 2
      (min ((A:ℤ) + 3*(1-((m 0 + m 2:ℕ):ℤ)+u)) (1-((m 1 + m 3:ℕ):ℤ)+v))
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)))
    (hw₃ : ∀ u v : ℕ, Bound 3 (min ((B:ℤ) + 2*(1-((m 0 + m 3:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)))
    (hw₇ : ∀ u v : ℕ, Bound 7 (min ((E:ℤ) + (1-((m 0 + m 1:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)))
    (hn : ((hankel (denominator poles m) P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ Set.Icc (0:ℝ) 1,
      log (q.den:ℝ) ≤ volume R * (lossTwo a x + lossThree b y + lossSeven d z) := by
  obtain ⟨x,hx,hx'⟩ := cost_two hR ha (s:=m 0+m 2) (t:=m 1+m 3) (by omega) (by omega) hw₂ hn
  obtain ⟨y,hy,hy'⟩ := cost_three hR hb (s:=m 0+m 3) (by omega) hw₃ hn
  obtain ⟨z,hz,hz'⟩ := cost_seven hR hd (s:=m 0+m 1) (by omega) hw₇ hn
  refine ⟨x,hx,y,hy,z,hz,?_⟩
  rw [log_den (denominator_support hp col), mul_add, mul_add]
  exact add_le_add (add_le_add hx' hy') hz'

end Erdos699.Peaks.Eight.FourPoint.Local
