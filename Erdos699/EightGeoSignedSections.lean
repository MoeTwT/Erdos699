module

public import Erdos699.EightGeoSignedFourth
public import Erdos699.EightGeoSignedCombine
public import Erdos699.EightGeoSignedVector
import Mathlib.Tactic.IntervalCases

/-! # A certificate for incompatibility of three families of restrictions -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.CrossLines
open MvPolynomial Line Wide Twelve CutGrid
set_option Elab.async false
set_option maxHeartbeats 2500000

def decode (u : List ℕ) (s : Bool) (p : GridPt) : ℕ :=
  if p.1 < 8 ∧ p.2 ≤ p.1 then
    u.getD (p.1*(p.1+1)/2 + coord s p.1 p.2) 0
  else 0

theorem decode_le (μ : GridPt → ℕ) (s : Bool) (p : GridPt) :
    decode (CutGrid.entries (CutGrid.flip μ s)) s p ≤ μ p := by
  rcases p with ⟨t,i⟩
  simp only [decode]
  split
  next h =>
    obtain ⟨ht,hi⟩ := h
    interval_cases t <;> interval_cases i <;> cases s <;> exact le_rfl
  next => exact Nat.zero_le _

def rowPoint (i : ℕ) (x : ℤ) : Point := (i,x)
def sidePoint (s : Bool) (i : ℕ) (x : ℤ) : Point := (x,slope s*x+offset s i)

def alongRow (d : ℕ) (μ : GridPt → ℕ) (p : Probe) : Bool :=
  p.f.test d (roots (p.i+1) (fun x => μ (p.i,x)))

def alongSide (d : ℕ) (μ : GridPt → ℕ) (s : Bool) (p : Probe) : Bool :=
  p.f.test d (roots 8 (part μ s p.i))

structure Certificate where
  k : ℤ
  t : Batch
  x : Batch
  y : Batch

def Certificate.valid (c : Certificate) (d : ℕ) (μ : GridPt → ℕ) : Bool :=
  decide (c.k ≠ 0) &&
  decide (jets Nat.cast c.t = Jet.init c.k) &&
  decide (jets (offset false) c.x = Jet.init 0) &&
  decide (jets (offset true) c.y = Jet.init 0) &&
  cancel (terms rowPoint c.t ++ terms (sidePoint false) c.x ++ terms (sidePoint true) c.y) &&
  c.t.all (alongRow d μ) && c.x.all (alongSide d μ false) && c.y.all (alongSide d μ true)

noncomputable section
variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

theorem parallel_three (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (j k : Fin 2) (hne : j ≠ k) (a : ℤ) :
    ∃ v : Jet, ∀ b : ℤ, Matches d b (restrict j a b F) v := by
  obtain ⟨A,B,C,D,E,G,e⟩ := parallel_coefficients j k hne a F d hd.le (by omega)
  obtain ⟨H,I,J,K,h⟩ := fourth_coefficient j k hne a F d hd.le hd3
  exact ⟨⟨A,B,C,D,E,G,H,I,J,K⟩,fun b => ⟨(e b).1,(e b).2.1,(e b).2.2,h b⟩⟩

def evalAt (F : Biv) (p : Point) : ℤ := eval ![p.1,p.2] F

theorem side_eval (s : Bool) (i : ℕ) (x : ℤ) :
    (restrict 1 (slope s) (offset s i) F).eval x = evalAt F (sidePoint s i x) := by
  have h : (Polynomial.evalRingHom x).comp (restrict 1 (slope s) (offset s i)) =
      eval ![x,slope s*x+offset s i] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [restrict]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [restrict,Line.coords]
  exact DFunLike.congr_fun h F

variable (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
include hf hd hd3 hm

theorem vanish_row (p : Probe) (h : alongRow d μ p = true) :
    p.f.act d (restrict 0 0 p.i F) = 0 := by
  apply test_ok h (restrict_ne_zero hf hd (by omega) 0 1 (by decide) 0 p.i)
    ((degree_le _ _ _ _).trans_eq hd)
  rw [roots_product]
  exact factors_dvd _ _ _ _ (vertical_coords p.i) _ _ _ (fun t _ => hm (p.i,t))

theorem vanish_side (s : Bool) (p : Probe) (h : alongSide d μ s p = true) :
    p.f.act d (restrict 1 (slope s) (offset s p.i) F) = 0 := by
  apply test_ok h (restrict_ne_zero hf hd (by omega) 1 0 (by decide) (slope s) (offset s p.i))
    ((degree_le _ _ _ _).trans_eq hd)
  rw [roots_product]
  exact factors_dvd _ _ _ _ (graph_coords _ _) _ _ _ (part_jets hm s p.i)

theorem side_zero (s : Bool) (b : Batch) (h : b.all (alongSide d μ s) = true)
    (hj : jets (offset s) b = Jet.init 0) : values (terms (sidePoint s) b) (evalAt F) = 0 := by
  obtain ⟨k,hk⟩ := parallel_three hd hd3 1 0 (by decide) (slope s)
  have he := combine hd3 (offset s) (sidePoint s) (evalAt F)
    (fun i => restrict 1 (slope s) (offset s i) F) k (fun i => hk _) (side_eval s) b
    (fun p hp => vanish_side hf hd hd3 hm s p (List.all_eq_true.mp h p hp))
  simpa only [hj,inner_init,zero_mul,zero_add] using he

theorem reject (h3 : (restrict 0 0 3 F).coeff d ≠ 0)
    {c : Certificate} (hc : c.valid d μ = true) : False := by
  simp only [Certificate.valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,ht⟩,hx⟩,hy⟩,hc⟩,at₀⟩,ax⟩,ay⟩ := hc
  have hv := values_zero _ (evalAt F) hc
  rw [values_append,values_append,side_zero hf hd hd3 hm false _ ax hx,
    side_zero hf hd hd3 hm true _ ay hy,add_zero,add_zero] at hv
  obtain ⟨k,hk⟩ := parallel_three hd hd3 0 1 (by decide) 0
  have he := combine hd3 Nat.cast rowPoint (evalAt F)
    (fun i => restrict 0 0 (i:ℤ) F) k (fun i => hk _)
    (fun i x => vertical_eval _ x F) c.t
    (fun p hp => vanish_row hf hd hd3 hm p (List.all_eq_true.mp at₀ p hp))
  rw [ht,inner_init,hv,add_zero] at he
  exact h3 ((hk 3).1.trans ((mul_eq_zero.mp he).resolve_left hn))

theorem reject_entry (hs : sectionOrder μ 3 = d) (s : Bool) {c : Certificate}
    (hc : c.valid d (decode (CutGrid.entries (CutGrid.flip μ s)) s) = true) : False := by
  have h3 : (restrict 0 0 3 F).coeff d ≠ 0 :=
    (saturated hf hd (by omega) 0 1 (by decide) 0 3 _ (vertical_coords 3) _ _
      (fun t _ => hm (3,t)) hs).1
  exact reject hf hd hd3 (fun p e he => hm p e (he.trans_le (decode_le μ s p))) h3 hc

end
end Erdos699.Peaks.Eight.Quint.Geo.CrossLines
