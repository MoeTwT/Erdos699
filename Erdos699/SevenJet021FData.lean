module

public import Erdos699.SevenJetGrid
public import Erdos699.SevenJet021FValues

/-!
# Interpolation data for peak positions 0, 2, 1

The residual polynomial has degree 246 in X = x−8 and Y = y−x.
Its table of natural coefficients starts with a positive constant.
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

def m021F : ℕ → ℕ
  | 0 => 344
  | 1 => 288
  | 2 => 242
  | 3 => 239
  | 4 => 192
  | 5 => 160
  | 6 => 134
  | _ => 0

def axis021F : ℕ → ℕ
  | 0 => 144
  | 1 => 109
  | 2 => 73
  | 3 => 31
  | _ => 0

set_option exponentiation.threshold 10000

private theorem fitsDegree021F {L : List (List ℕ)} (h : fits021F L = true) :
    Jet.degree (Jet.Pack.terms L) 246 := by
  simp only [fits021F, List.all_eq_true, decide_eq_true_eq] at h
  intro w hw
  obtain ⟨⟨a,i⟩,ha,hb⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨c,j⟩,hc,rfl⟩ := List.mem_map.mp hb
  have hrow : a.length + i ≤ 247 := h _ ha
  have hu : j < a.length + 0 := List.snd_lt_of_mem_zipIdx hc
  change i+j ≤ 246
  omega

private theorem sumWeight021F (L : List (List ℕ)) :
    Jet.weight (Jet.Pack.terms L) = total021F L := by
  let F := fun row : List ℕ × ℕ =>
    row.1.zipIdx.map fun u => (⟨row.2, u.2, u.1⟩ : Jet.Term)
  have haux (A : List (List ℕ × ℕ)) :
      Jet.weight (A.flatMap F) = ((A.map Prod.fst).map List.sum).sum := by
    induction A with
    | nil => simp [Jet.weight]
    | cons a A ih =>
      have hrow : Jet.weight (F a) = a.1.sum := by
        change ((a.1.zipIdx.map (fun u => (⟨a.2,u.2,u.1⟩ : Jet.Term))).map Jet.Term.c).sum = _
        rw [List.map_map]
        change (a.1.zipIdx.map Prod.fst).sum = _
        rw [List.zipIdx_map_fst]
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [← ih, ← hrow]
      simp only [Jet.weight, List.map_append, List.sum_append]
  change Jet.weight (L.zipIdx.flatMap F) = _
  rw [haux, List.zipIdx_map_fst]
  rfl

noncomputable def model021F : Jet.Model := ⟨axis021F,0,0,246,Jet.Pack.terms grid021F⟩

theorem degree021F : Jet.degree (Jet.Pack.terms grid021F) 246 :=
  fitsDegree021F size021F

theorem degreeZero021F : Jet.degree (Jet.Pack.terms []) 246 := by
  intro w hw
  simp [Jet.Pack.terms] at hw

theorem weight021F :
    Jet.weight (Jet.Pack.terms grid021F) + Jet.weight (Jet.Pack.terms []) ≤ 2^5471 := by
  rw [sumWeight021F, sumWeight021F]
  exact sum021F

theorem bound021F :
    (Jet.weight (Jet.Pack.terms grid021F) + Jet.weight (Jet.Pack.terms [])) * 9^246 < 2^6251 := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ weight021F) (by decide +kernel)

private theorem head_le_horner (L : List (List ℕ)) (x y : ℕ) :
    ((L.headD []).headD 0) ≤ Jet.Pack.horner L x y := by
  cases L with
  | nil => exact le_rfl
  | cons row tail =>
    cases row with
    | nil => exact Nat.zero_le _
    | cons c rest =>
      simp only [Jet.Pack.horner, List.foldr_cons]
      exact (Nat.le_add_left c _).trans (Nat.le_add_left _ _)

theorem positive021F (x y : ℕ) : 0 < Jet.Pack.horner grid021F x y :=
  const021F.trans_le (head_le_horner _ x y)

end Erdos699.Seven
