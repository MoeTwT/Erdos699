module

public import Erdos699.EightGenusPrice
import Mathlib.Data.List.GetD

/-!
# Integer cuts with genus and support bounds

A terminal test consists of three inequalities known to be inconsistent.
This permits the use of exact moment identities at the leaves.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
set_option Elab.async false
set_option maxHeartbeats 1500000

structure Witness where
  den : ℕ
  g : ℕ
  t : ℕ
  eqs : List ℤ
  cuts : List (ℕ × ℕ)

structure Test where
  a : Row
  b : Row
  c : Row

def Test.impossible (x : List ℕ) (t : Test) : Prop :=
  0 ≤ dot (1::x) t.a → 0 ≤ dot (1::x) t.b → 0 ≤ dot (1::x) t.c → False

def total : List Row → List ℤ → Row
  | r::rs, k::ks => if k = 0 then total rs ks else add (mul k r) (total rs ks)
  | _, _ => []

def proves (G N : ℕ) (e c : List Row) (w : Witness) (r : Row) :=
  decide (0 < w.den) &&
    good w.den w.g w.t G N (add (mul w.den r) (add (total e w.eqs) (sub c w.cuts)))

inductive Proof where
  | done (w : Witness)
  | cut (r : Row) (w : Witness) (next : Proof)
  | split (r : Row) (yes no : Proof)
  | clash (i : ℕ) (a b c : Witness)

def run (G N : ℕ) (ts : List Test) (e c : List Row) : Proof → Bool
  | .done w => proves G N e c w [-1]
  | .cut r w p => proves G N e c w r && run G N ts e (r::c) p
  | .split r p q => run G N ts e (r::c) p && run G N ts e (add [-1] (mul (-1) r)::c) q
  | .clash i a b d =>
    let t := ts.getD i ⟨[-1],[],[]⟩
    proves G N e c a t.a && proves G N e c b t.b && proves G N e c d t.c

def check (G N : ℕ) (e c : List Row) (p : Proof) := run G N [] e c p

variable {x : List ℕ} {e c : List Row} {G N : ℕ}

private theorem dot_total (he : Zeros x e) (ks : List ℤ) :
    dot (1::x) (total e ks) = 0 := by
  induction e generalizing ks with
  | nil => cases ks <;> rfl
  | cons a e ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      have ht := ih (fun r hr => he _ (List.mem_cons_of_mem _ hr)) ks
      rw [total]
      split
      · exact ht
      · rw [dot_add,dot_mul,he a (by simp),ht]
        simp

private theorem dot_sub (hc : Holds x c) (ws : List (ℕ × ℕ)) :
    dot (1::x) (sub c ws) ≤ 0 := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    rcases w with ⟨i,k⟩
    have ha : 0 ≤ dot (1::x) (c.getD i []) := by
      by_cases h : i < c.length
      · rw [List.getD_eq_getElem _ _ h]
        exact hc _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact le_rfl
    rw [sub,dot_add,dot_mul]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) ha) ih

theorem proves_ok (hG : energy x ≤ G) (hN : support x ≤ N) (he : Zeros x e) (hc : Holds x c) {w : Witness} {r : Row}
    (hp : proves G N e c w r = true) : 0 ≤ dot (1::x) r := by
  simp only [proves,Bool.and_eq_true,decide_eq_true_eq] at hp
  have h := good_sound hp.1 hG hN hp.2
  rw [dot_add,dot_add,dot_mul,dot_total he] at h
  have hh := dot_sub hc w.cuts
  by_contra hn
  have ht := mul_le_mul_of_nonneg_left (show dot (1::x) r ≤ -1 by omega)
    (show 0 ≤ (w.den:ℤ) by omega)
  rw [mul_neg_one] at ht
  omega

private theorem extend (hc : Holds x c) {r : Row} (hr : 0 ≤ dot (1::x) r) :
    Holds x (r::c) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | ha
  · exact hr
  · exact hc _ ha

theorem run_reject (hG : energy x ≤ G) (hN : support x ≤ N) {ts : List Test}
    (ht : ∀ t ∈ ts, Test.impossible x t) (he : Zeros x e) (hc : Holds x c) {p : Proof} (h : run G N ts e c p = true) : False := by
  induction p generalizing c with
  | done w =>
    have hg := proves_ok hG hN he hc (w:=w) (r:=[-1]) h
    cases x <;> simp [dot] at hg
  | cut r w p ih =>
    rw [run,Bool.and_eq_true] at h
    exact ih (extend hc (proves_ok hG hN he hc h.1)) h.2
  | split r p q ih jq =>
    rw [run,Bool.and_eq_true] at h
    by_cases hr : 0 ≤ dot (1::x) r
    · exact ih (extend hc hr) h.1
    · apply jq (extend hc (r:=add [-1] (mul (-1) r)) ?_) h.2
      rw [dot_add,dot_mul]
      have hz : dot (1::x) [-1] = -1 := by cases x <;> simp [dot]
      rw [hz]
      omega

  | clash i a b d =>
    have hx : Test.impossible x (ts.getD i ⟨[-1],[],[]⟩) := by
      by_cases hi : i < ts.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact ht _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
        intro hn
        cases x <;> simp [dot] at hn
    simp only [run,Bool.and_eq_true] at h
    exact hx (proves_ok hG hN he hc h.1.1) (proves_ok hG hN he hc h.1.2)
      (proves_ok hG hN he hc h.2)

theorem reject (hG : energy x ≤ G) (hN : support x ≤ N)
    (he : Zeros x e) (hc : Holds x c) {p : Proof} (h : check G N e c p = true) : False :=
  run_reject hG hN (ts:=[]) (by simp) he hc (p:=p) h

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
