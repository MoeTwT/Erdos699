module

public import Erdos699.SevenJetDenseArithmetic
public import Erdos699.SevenJetSigned
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor

/-!
# Checking signed Taylor coefficients with compact rows
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense
open Finset Pack

private theorem row_bound {a : List ℕ} {L : List (List ℕ)} {D : ℕ}
    (hL : degree (terms L) D) (ha : a ∈ L) :
    degree (terms [a]) D ∧ weight (terms [a]) ≤ weight (terms L) := by
  have ha' : a ∈ L.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact ha
  obtain ⟨⟨b, i⟩, hm, he⟩ := List.mem_map.mp ha'
  change b = a at he
  subst b
  let F := fun row : List ℕ × ℕ =>
    row.1.zipIdx.map fun u => (⟨row.2, u.2, u.1⟩ : Term)
  constructor
  · intro w hw
    simp only [terms, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hw
    obtain ⟨⟨c,j⟩, hc, rfl⟩ := List.mem_map.mp hw
    have ht : (⟨i,j,c⟩ : Term) ∈ terms L :=
      List.mem_flatMap.mpr ⟨(a,i),hm,List.mem_map.mpr ⟨(c,j),hc,rfl⟩⟩
    have hd := hL _ ht
    change i+j ≤ D at hd
    change 0+j ≤ D
    omega
  · have hw : weight (terms [a]) = weight (F (a,i)) := by
      simp [terms, weight, F, List.zipIdx_cons, Function.comp_def]
    obtain ⟨U,V,he⟩ := List.append_of_mem hm
    rw [hw]
    change weight (F (a,i)) ≤ weight (L.zipIdx.flatMap F)
    rw [he, List.flatMap_append, List.flatMap_cons]
    simp only [weight, List.map_append, List.sum_append]
    omega

private theorem row_expand {a : List ℕ} {s t k D r : ℕ}
    (hd : degree (terms [a]) D) (hst : s+t < 7) (hk : 3 ≤ k) :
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

private theorem small_mod (a : List ℕ) (z r s t : ℕ) :
    a.foldr (step (2^(z*r)) z (t-s) (s-t)) 0 ≡
      a.foldr (fun c v => (2^z+(t-s)-(s-t))*v+c) 0 [MOD 2^(z*r)] := by
  induction a with
  | nil => exact Nat.ModEq.refl _
  | cons c a ih =>
    simp only [List.foldr_cons]
    apply (Pack.step_mod _ _ _ _ _ _).trans
    exact (ih.mul_left _).add (Nat.ModEq.refl _)

private theorem compact_mod {a : List ℕ} {D h r s t : ℕ}
    (hd : degree (terms [a]) D) (hw : weight (terms [a]) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) :
    compact a h r s t ≡
      a.foldr (fun c v => (2^((h+1)*(r+1))+(t-s)-(s-t))*v+c) 0
        [MOD 2^((h+1)*r*r)] := by
  apply compact_mod_general (f:=fun i => jet (terms [a]) 0 ((t:ℤ)-s) 0 i)
  · intro i
    exact (Pack.jet_le hd (by decide) (by omega) 0 i).trans_lt hw
  · apply (Int.natCast_modEq_iff.mpr (small_mod a (h+1) r s t)).trans
    rw [row_expand (r:=r) hd hst (by omega)]
    exact cut_high_digits _ (by omega) (by omega)
  · have hk : 3 ≤ (h+1)*(r+1) :=
      Nat.le_trans (by omega : 3 ≤ h+1) (Nat.le_mul_of_pos_right _ (by omega))
    rw [row_expand (r:=r) hd hst hk]
    exact cut_high_digits _ (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

private theorem dense_mod {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hw : weight (terms L) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) :
    pack L h r s t 0 ≡
      horner L (2^((h+1)*r)-(8-s)) (2^((h+1)*(r+1))+(t-s)-(s-t))
        [MOD 2^((h+1)*r*r)] := by
  have hr (a : List ℕ) (ha : a ∈ L) :
      degree (terms [a]) D ∧ weight (terms [a]) * 9^D < 2^h := by
    obtain ⟨hd',hw'⟩ := row_bound hd ha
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

private theorem packed_lt (L : List (List ℕ)) (h r s t : ℕ) :
    packed L h r s t < 2^(h*r*r) := by
  cases L with
  | nil => simp [packed]
  | cons a L =>
    simp only [packed, List.foldr_cons, Pack.step, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)

theorem valid_of_dense {L R : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hdR : degree (terms R) D)
    (hb : (weight (terms L) + weight (terms R)) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) (hp : pack L h r s t 0 = pack R h r s t 0) :
    Signed.valid (terms L) (terms R) s (t+8-s) r = true := by
  have hb' := hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))
  rw [Nat.add_mul] at hb
  have hl := dense_mod (r:=r) hd (by omega) hst hh
  have hr := dense_mod (r:=r) hdR (by omega) hst hh
  rw [hp] at hl
  apply Signed.valid_of_packed hd hdR hb' hst (by omega)
  have hmod := ((Pack.packed_mod L (h+1) r s t).trans hl.symm).trans
    (hr.trans (Pack.packed_mod R (h+1) r s t).symm)
  exact hmod.eq_of_lt_of_lt (packed_lt _ _ _ _ _) (packed_lt _ _ _ _ _)

end Erdos699.Seven.Jet.Dense
