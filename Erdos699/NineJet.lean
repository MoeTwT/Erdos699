module

public import Erdos699.FourteenJet
public import Erdos699.NineRamp
public import Erdos699.SevenJetDenseWide
import all Erdos699.FourteenJet
import all Erdos699.SevenJetDense
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetPack
import all Erdos699.SevenJetModel

/-!
# Positive interpolation polynomials in the ninth column

The ninth-column residue triangle is contained in the fourteenth-column
triangle, so the packed Taylor tests with shifts x−8 and y−x apply directly.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Interpolation
open Erdos699.Seven Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack Finset Slots Fourteen.Interpolation

/-- The coordinate factors meet the missing part of each jet order. -/
theorem interpolated {n j D B A M E : ℕ} {axis m pos : ℕ → ℕ} {L : List (List ℕ)}
    (hij : 9 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hm : ∑ s ∈ range 9, m s = M) (ha : ∑ s ∈ range 9, axis s = A)
    (he : E+(A+A+D) = M)
    (hdegree : degree (terms L) D) (hweight : weight (terms L) ≤ 2^B)
    (hpos : 0 < horner L 0 0)
    (hcheck : ∀ s t : ℕ, s+t < 9 → Valid (terms L) s t (m (s+t) - (axis s + axis t))) :
    n^E ≤ 1680^M * 2^B * ∏ p ∈ indices 9, top n 9 p ^ m (pos p) := by
  let x := j
  let y := n-j
  have hx : 9 < x := hij
  have hxy : x ≤ y := by unfold x y; omega
  have hy : y ≤ n := Nat.sub_le n j
  let F := block x axis * block y axis * eval (terms L) x (y-x+8)
  have hF : 0 < F := by
    rw [horner_eval] at hpos
    exact Nat.mul_pos (Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _))
      (hpos.trans_le (Model.lower_eval _))
  have hb : F ≤ 2^B * n^(A+A+D) := by
    have hl := upper hdegree (by omega : x ≤ n) (by omega : y-x+8 ≤ n) (by omega)
    have hu := hl.trans (Nat.mul_le_mul_right _ hweight)
    apply (Nat.mul_le_mul (Nat.mul_le_mul (block_upper (by omega : x ≤ n) ha)
      (block_upper hy ha)) hu).trans_eq
    rw [pow_add, pow_add]
    exact (show ∀ a b c : ℕ, a*a*(b*c) = b*(a*a*c) by intros; ring) _ _ _
  apply weighted hij hj ht hd hbad hm he hF hb
  intro s t q hst hs ht'
  have hu := divides hdegree (by omega : 8 ≤ x) hxy hs ht' (hcheck s t hst)
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (block_dvd (by omega) hs axis)
    (block_dvd (by omega) ht' axis)) hu

def fits (d : ℕ) (L : List (List ℕ)) : Bool :=
  L.zipIdx.all fun row => decide (row.1.length + row.2 ≤ d+1)

def total (L : List (List ℕ)) : ℕ := (L.map List.sum).sum

private theorem fitsDegree {d : ℕ} {L : List (List ℕ)} (h : fits d L = true) :
    Jet.degree (Jet.Pack.terms L) d := by
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at h
  intro w hw
  obtain ⟨⟨a,i⟩,ha,hb⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨c,j⟩,hc,rfl⟩ := List.mem_map.mp hb
  have hrow : a.length + i ≤ d+1 := h _ ha
  have hu : j < a.length + 0 := List.snd_lt_of_mem_zipIdx hc
  change i+j ≤ d
  omega

private theorem sumWeight (L : List (List ℕ)) :
    Jet.weight (Jet.Pack.terms L) = total L := by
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

/- A compact inner evaluation stores the signed Taylor digits of each row before
spreading them to the full precision used for the two-variable expansion. -/
section
open Dense

private theorem row_expand {a : List ℕ} {s t k D r : ℕ}
    (hd : degree (terms [a]) D) (hst : s+t < 9) (hk : 3 ≤ k) :
    (↑(a.foldr (fun c v => (2^k+(t-s)-(s-t))*v+c) 0) : ℤ) =
      ∑ i ∈ range (D+r+1), jet (terms [a]) 0 ((t:ℤ)-s) 0 i * (2:ℤ)^(k*i) := by
  have he : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let y := 2^k+(t-s)-(s-t)
  have hcast : (↑(y+8) : ℤ) - 8 = 2^k + ((t:ℤ)-s) := by
    dsimp [y]
    rw [show (2:ℤ)^k = ↑((2:ℕ)^k) by simp]
    omega
  have hd' : degree (terms [a]) (D+r) :=
    fun w hw => (hd w hw).trans (Nat.le_add_right _ _)
  have hy : a.foldr (fun c v => (2^k+(t-s)-(s-t))*v+c) 0 = horner [a] 0 y := by
    simp [horner, y]
  rw [hy, horner_eval, cast_eval (by omega) (by omega), hcast,
    show (↑(0+8:ℕ) : ℤ)-8 = 0+0 by decide, expansion hd', sum_eq_single 0]
  · simp only [pow_zero, one_mul, pow_mul]
  · intro i _ hi
    simp [zero_pow hi]
  · simp

private theorem compact_mod {a : List ℕ} {D h r s t : ℕ}
    (hd : degree (terms [a]) D) (hw : weight (terms [a]) * 9^D < 2^h)
    (hst : s+t < 9) (hh : 3 ≤ h) :
    compact a h r s t ≡
      a.foldr (fun c v => (2^((h+1)*(r+1))+(t-s)-(s-t))*v+c) 0
        [MOD 2^((h+1)*r*r)] := by
  apply compact_mod_general (f:=fun i => jet (terms [a]) 0 ((t:ℤ)-s) 0 i)
  · intro i
    exact (Pack.jet_le hd (by decide) (by omega) 0 i).trans_lt hw
  · apply (Int.natCast_modEq_iff.mpr (Dense.small_mod a (h+1) r s t)).trans
    rw [row_expand (r:=r) hd hst (by omega)]
    exact cut_high_digits _ (by omega) (by omega)
  · have hk : 3 ≤ (h+1)*(r+1) :=
      Nat.le_trans (by omega : 3 ≤ h+1) (Nat.le_mul_of_pos_right _ (by omega))
    rw [row_expand (r:=r) hd hst hk]
    exact cut_high_digits _ (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

private theorem dense_mod {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hw : weight (terms L) * 9^D < 2^h)
    (hst : s+t < 9) (hh : 3 ≤ h) :
    pack L h r s t 0 ≡
      horner L (2^((h+1)*r)-(8-s)) (2^((h+1)*(r+1))+(t-s)-(s-t))
        [MOD 2^((h+1)*r*r)] := by
  have hr (a : List ℕ) (ha : a ∈ L) :
      degree (terms [a]) D ∧ weight (terms [a]) * 9^D < 2^h := by
    obtain ⟨hd',hw'⟩ := Dense.row_bound hd ha
    exact ⟨hd',(Nat.mul_le_mul_right _ hw').trans_lt hw⟩
  clear hd hw
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons a L ih =>
    have ha := hr a (List.mem_cons_self)
    have hl := ih fun b hb => hr b (List.mem_cons_of_mem _ hb)
    simp only [pack, horner, List.foldr_cons] at hl ⊢
    apply (Pack.step_mod _ _ _ _ _ _).trans
    rw [Nat.add_zero]
    exact (hl.mul_left _).add (compact_mod ha.1 ha.2 hst hh)

private theorem valid_dense {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hb : weight (terms L) * 14^D < 2^h)
    (hst : s+t < 9) (hh : 4 ≤ h) (hp : widePack L h r s t 0 = 0) :
    Valid (terms L) s t r := by
  rw [widePack_eq] at hp
  have h9 : weight (terms L) * 9^D < 2^h :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 9 ≤ 14) D)).trans_lt hb
  have hl := dense_mod (r:=r) hd h9 hst (by omega)
  rw [hp] at hl
  refine valid_of_packed hd (hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    (by omega) (by omega) ?_
  have q := Fourteen.Interpolation.packed_mod L (h+1) r s t
  rw [Nat.sub_eq_zero_of_le (by omega : s ≤ 8), Nat.add_zero] at q
  apply (q.trans hl.symm).eq_of_lt_of_lt _ (by positivity)
  cases L with
  | nil => simp [Fourteen.Interpolation.packed]
  | cons a L =>
    simp only [Fourteen.Interpolation.packed, List.foldr_cons, Pack.step,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)

end

noncomputable def row (L : List (List ℕ)) (h : ℕ) (m axis : ℕ → ℕ) (s : ℕ) : Bool :=
  (List.range (9-s)).all fun t =>
    let r := m (s+t) - (axis s + axis t)
    decide (r = 0) || decide (Dense.widePack L h r s t 0 = 0)

/-- From a positive table and nine packed row checks, recover all 45 jet conditions. -/
theorem certificate {n j D B A M E C h : ℕ} {axis m pos : ℕ → ℕ} {L : List (List ℕ)}
    (hij : 9 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hm : ∑ s ∈ range 9, m s = M) (ha : ∑ s ∈ range 9, axis s = A)
    (he : E+(A+A+D) = M)
    (hf : fits D L = true) (hw : total L ≤ 2^B)
    (hp : 0 < ((L.headD []).headD 0))
    (hh : 4 ≤ h) (hb : 2^B * 14^D < 2^h) (hc : 1680^M * 2^B ≤ 2^C)
    (hr : ∀ s : ℕ, s < 9 → row L h m axis s = true) :
    n^E ≤ 2^C * ∏ p ∈ indices 9, top n 9 p ^ m (pos p) := by
  have hdeg := fitsDegree hf
  have hwt : weight (terms L) ≤ 2^B := (sumWeight L).trans_le hw
  have hpos : 0 < horner L 0 0 := hp.trans_le (head_le_horner _ _ _)
  have hjets (s t : ℕ) (hst : s+t < 9) :
      Valid (terms L) s t (m (s+t) - (axis s + axis t)) := by
    have hs := hr s (by omega)
    simp only [row, List.all_eq_true, List.mem_range] at hs
    have hu := hs t (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with hz | hz
    · rw [hz]
      exact valid_zero _ _ _
    exact valid_dense hdeg ((Nat.mul_le_mul_right _ hwt).trans_lt hb) (by omega) hh hz
  exact (interpolated hij hj ht hd hbad hm ha he hdeg hwt hpos hjets).trans
    (Nat.mul_le_mul_right _ hc)

end Erdos699.Peaks.Nine.Interpolation
