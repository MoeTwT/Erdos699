module

public import Erdos699.EightHighInterpolate

/-! # A discrete convex bound from auxiliary curves

For q ≥ 1 the charge is bounded above by m(m−1)/2 + q(q−1)/2, with
equality at q−1, q, q+1 and q+2. We bound its sum directly by interpolation
with a lower-degree curve, without a genus formula.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000

def threshold (d : ℕ) : ℕ := if d < 14 then 2 else if d < 19 then 3 else 4

def limit (d q : ℕ) := (d-1)*(d-2)/2 + 12*q*(q-1)
def charge (q m : ℕ) := (q-1)*m + (2*m-(2*q+1))

def plans (d : ℕ) : List (ℕ × List ℕ) :=
  match d with
  | 11 => [(10,[23,12,6]), (9,[22,13,2]), (9,[24,9,4]), (8,[24,10])]
  | 12 => [(10,[23,18,2]), (10,[24,13,5]), (9,[24,15])]
  | 14 => [(12,[24,19,8,1]), (11,[24,22,3]), (11,[24,20,3,1]), (11,[24,23,1,1]), (11,[24,19,5])]
  | 15 => [(13,[24,23,10,1]), (12,[24,23,4,2]), (12,[24,20,6,2])]
  | 16 => [(14,[24,24,13,2]), (13,[24,19,14]), (15,[24,24,8,6,3])]
  | 17 => [(16,[24,23,18,7]), (14,[24,19,19]), (16,[24,24,16,8])]
  | 18 => [(16,[24,24,20,5]), (15,[24,22,21,1]), (15,[23,23,22]), (15,[24,24,21])]
  | 19 => [(18,[24,24,24,10,1]), (17,[24,24,20,4,2,2])]
  | 20 => [(18,[24,24,24,10,1]), (17,[24,24,24,4,2]), (17,[24,23,22,6,2])]
  | _ => []

def floorB (d q T c : ℕ) :=
  max ((q+1)*c) (max (T-q*(24-c)) (if T < 5*d+6 then
    (limit d q + (2*q+1)*c + 2 - (q-1)*T)/2 else 0))

def passes (d : ℕ) (f : ℕ → ℕ) (x : ℕ × List ℕ) :=
  decide (x.1 < d) && x.2.all (fun m => decide (m ≤ 24)) &&
    decide (cost 0 x.2 < (x.1+1)*(x.1+2)/2) && decide (d*x.1 < gain f x.2)

def checked (d T c : ℕ) : Bool :=
  let q := threshold d
  let B := floorB d q T c
  decide (c = 0 ∧ 0 < B) || decide (T < 5*d+6 ∧ T < B) ||
    (plans d).any (passes d (lower q T B c))

def allChecked (d : ℕ) : Bool :=
  (List.range 5).all fun i => (List.range 25).all fun c => checked d (5*d+2+i) c

def degrees : List ℕ := [11,12,14,15,16,17,18,19,20]

theorem verified : degrees.all allChecked = true := by decide +kernel

theorem charge_bound {d : ℕ} {P : Finset GridPt} {μ : GridPt → ℕ} {F : Biv}
    (hf : Prime F) (hd : F.totalDegree = d) (hs : d ∈ degrees) (hp : P.card = 24)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (ht : 5*d+2 ≤ ∑ p ∈ P, μ p) :
    (∑ p ∈ P, charge (threshold d) (μ p)) ≤ limit d (threshold d) := by
  by_contra! h
  let q := threshold d
  let Q := P.filter fun p => q < μ p
  let c := Q.card
  let S := ∑ p ∈ P, μ p
  let V := ∑ p ∈ Q, μ p
  let T := min S (5*d+6)
  let B := floorB d q T c
  have hq : Q ⊆ P := filter_subset _ _
  have hc : c ≤ 24 := (card_le_card hq).trans_eq hp
  have hh (p) (h : p ∈ Q) : q < μ p := (mem_filter.mp h).2
  have hl (p) (h : p ∈ P \ Q) : μ p ≤ q := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact Nat.le_of_not_gt fun ht => h₂ (mem_filter.mpr ⟨h₁,ht⟩)
  have he : (∑ p ∈ P, charge q (μ p)) + (2*q+1)*c = (q-1)*S + 2*V := by
    have eq (p) : charge q (μ p) + (if q < μ p then 2*q+1 else 0) =
        (q-1)*μ p + (if q < μ p then 2*μ p else 0) := by
      unfold charge
      split <;> omega
    have hz := sum_congr (s₁:=P) (s₂:=P) rfl fun p _ => eq p
    simp only [sum_add_distrib,← sum_filter,← mul_sum,sum_const,smul_eq_mul] at hz
    change (∑ p ∈ P, charge q (μ p)) + (2*(c*q)+c*1) = (q-1)*S + 2*V at hz
    rw [show 2*(c*q)+c*1 = (2*q+1)*c by ring] at hz
    exact hz
  have hvs : V ≤ S := sum_le_sum_of_subset hq
  have hts : T ≤ S := min_le_left _ _
  have hte : T < 5*d+6 → S = T := fun h => by unfold T at *; omega
  have hb : B ≤ V := by
    refine max_le ?_ (max_le ?_ ?_)
    · have hu : ∑ _p ∈ Q, (q+1) ≤ ∑ p ∈ Q, μ p := sum_le_sum hh
      rwa [sum_const,smul_eq_mul,Nat.mul_comm] at hu
    · have hu : ∑ p ∈ P \ Q, μ p ≤ ∑ _p ∈ P \ Q, q := sum_le_sum hl
      rw [sum_const,smul_eq_mul,card_sdiff_of_subset hq,hp,Nat.mul_comm] at hu
      have hu' : (∑ p ∈ P \ Q, μ p) + V = S := sum_sdiff hq
      change (∑ p ∈ P \ Q, μ p) ≤ q*(24-c) at hu
      clear * - hu hu' hts
      omega
    · split
      · next hlt =>
        change limit d q < ∑ p ∈ P, charge q (μ p) at h
        rw [hte hlt] at he
        clear * - h he
        omega
      · exact Nat.zero_le _
  have hu : checked d T c = true := by
    have ha := List.all_eq_true.mp verified d hs
    have ht' : 5*d+2 ≤ T := le_min ht (by omega)
    have hx : T ≤ 5*d+6 := min_le_right _ _
    rw [allChecked] at ha
    have hh' := List.all_eq_true.mp ha (T-(5*d+2)) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le ht'] using List.all_eq_true.mp hh' c
      (List.mem_range.mpr (by omega))
  unfold checked at hu
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hu
  rcases hu with (⟨hc',hb'⟩ | ⟨ht',hb'⟩) | ⟨x,_,hx⟩
  · have hv : V = 0 := by
      have : Q = ∅ := card_eq_zero.mp hc'
      simp [V,this]
    exact (show 0 < B from hb').not_ge (hb.trans_eq hv)
  · exact (show T < B from hb').not_ge (hb.trans (hvs.trans_eq (hte ht')))
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
  obtain ⟨⟨⟨hxd,hxm⟩,hxc⟩,hxg⟩ := hx
  obtain ⟨u,huc,hug⟩ := interpolate (P:=P) (μ:=μ) (f:=lower q T B c)
    (fun m hm => subset_lower hp hq rfl hh hl hts hb hm) x.2 hxm 0 (fun _ => 0) (by simp)
  simp only [zero_mul,mul_zero,Nat.zero_div,sum_const_zero,zero_add] at huc hug
  have ha := auxiliary hf hm u (hxd.trans_eq hd.symm) (huc.trans_lt hxc)
  rw [hd] at ha
  exact hxg.not_ge (hug.trans ha)

end Erdos699.Peaks.Eight.Quint.Geo.High
