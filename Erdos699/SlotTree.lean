module

public import Erdos699.CapTree

/-!
# Certificates that retain the positions of the largest prime powers

At a leaf we check a weighted sum both with one reduced weight and with
a bound on the sum of any two coordinates. These are the two possibilities
supplied by the position argument in the final comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.SlotTree
open Finset CapTree

def safe (m T : ℕ) (f : ℕ → ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, m*(ps.map f).sum + 20 ≤ T + f p ∧
    ∀ q ∈ ps, p ≠ q → f p + f q ≤ 1202 → m*(ps.map f).sum + 20 ≤ T

def secure (m T : ℕ) (B : Bounds) : Bool :=
  let S := (B.map Prod.snd).sum
  B.all fun x =>
    decide (m*S+20 ≤ T+x.2) &&
      B.all fun y => decide (x.1 = y.1 ∨ m*S+20 ≤ T ∨
        m*S+20+m*1202 ≤ T + m*x.2 + m*y.2)

private theorem sum_mono {B : Bounds} {f : ℕ → ℕ} (h : ∀ x ∈ B, f x.1 ≤ x.2) :
    (B.map fun x => f x.1).sum ≤ (B.map Prod.snd).sum := by
  induction B with
  | nil => exact le_rfl
  | cons x B ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem subtract_one {f : ℕ → ℕ} {B : Bounds} {x : ℕ × ℕ}
    (h : ∀ w ∈ B, f w.1 ≤ w.2) (hx : x ∈ B) :
    (B.map fun w => f w.1).sum + x.2 ≤ (B.map Prod.snd).sum + f x.1 := by
  induction B with
  | nil => simp at hx
  | cons w B ih =>
    have hw := h w (List.mem_cons_self ..)
    have h' : ∀ z ∈ B, f z.1 ≤ z.2 := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have ht := sum_mono h'
      omega
    · have := ih h' hx
      omega

private theorem subtract_two {f : ℕ → ℕ} {B : Bounds} {x y : ℕ × ℕ}
    (h : ∀ w ∈ B, f w.1 ≤ w.2) (hx : x ∈ B) (hy : y ∈ B) (hne : x.1 ≠ y.1) :
    (B.map fun w => f w.1).sum + x.2 + y.2 ≤ (B.map Prod.snd).sum + f x.1 + f y.1 := by
  induction B with
  | nil => simp at hx
  | cons w B ih =>
    have hw := h w (List.mem_cons_self ..)
    have h' : ∀ z ∈ B, f z.1 ≤ z.2 := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · contradiction
    · have := subtract_one h' hy'
      omega
    · have := subtract_one h' hx'
      omega
    · have := ih h' hx' hy'
      omega

private theorem leaf_sound {m T : ℕ} {f : ℕ → ℕ} {B : Bounds} (hm : 1 ≤ m)
    (hb : ∀ x ∈ B, f x.1 ≤ x.2) (h : secure m T B = true) :
    safe m T f (B.map Prod.fst) := by
  simp only [secure, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  simp only [List.map_map, Function.comp_def]
  have h1 := subtract_one hb hx
  have hx' := hb x hx
  constructor
  · have hh := (h x hx).1
    have ht := Nat.mul_le_mul_left m h1
    have hxmul := Nat.mul_le_mul_left m hx'
    have hv := Nat.mul_le_mul_right (x.2-f x.1) hm
    rw [Nat.one_mul, Nat.mul_sub] at hv
    rw [Nat.mul_add, Nat.mul_add] at ht
    omega
  · intro q hq hne hsum
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    rcases (h x hx).2 y hy with he | hu | hu
    · contradiction
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega :
        (B.map fun w => f w.1).sum ≤ (B.map Prod.snd).sum)) _).trans hu
    · have ht := Nat.mul_le_mul_left m (subtract_two hb hx hy hne)
      have hv := Nat.mul_le_mul_left m hsum
      simp only [Nat.mul_add] at ht hv
      omega

def walk (L : List Edge) (m T : ℕ) : ℕ → Bounds → Tree → Bool
  | 0, _, _ => false
  | _+1, B, .node _ [] => secure m T B
  | k+1, B, .node i [left,right] =>
    match L[i]? with
    | none => false
    | some (p,a,q,b) => walk L m T k (cap B p a) left && walk L m T k (cap B q b) right
  | _+1, _, _ => false

private theorem cap_ok {B : Bounds} {f : ℕ → ℕ} {p a : ℕ}
    (h : ∀ x ∈ B, f x.1 ≤ x.2) (hp : f p ≤ a) :
    ∀ x ∈ cap B p a, f x.1 ≤ x.2 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  dsimp only
  split
  · rename_i he
    exact le_min (h y hy) (he.symm ▸ hp)
  · exact h y hy

theorem walk_sound {L : List Edge} {m T : ℕ} {f : ℕ → ℕ} (hm : 1 ≤ m)
    (he : ∀ e ∈ L, holds f e) (fuel : ℕ) (B : Bounds) (c : Tree)
    (hb : ∀ x ∈ B, f x.1 ≤ x.2) (h : walk L m T fuel B c = true) :
    safe m T f (B.map Prod.fst) := by
  induction fuel generalizing B c with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rcases c with ⟨idx,kids⟩
    rcases kids with _ | ⟨left, _ | ⟨right, _ | ⟨other, rest⟩⟩⟩
    · exact leaf_sound hm hb h
    · simp [walk] at h
    · cases he' : L[idx]? with
      | none => simp [walk, he'] at h
      | some e =>
        rcases e with ⟨p,a,q,b⟩
        simp only [walk, he', Bool.and_eq_true] at h
        rcases he _ (List.mem_of_getElem? he') with hl | hr
        · simpa only [cap, List.map_map, Function.comp_def] using
            ih (cap B p a) left (cap_ok hb hl) h.1
        · simpa only [cap, List.map_map, Function.comp_def] using
            ih (cap B q b) right (cap_ok hb hr) h.2
    · simp [walk] at h

end Erdos699.Peaks.SlotTree
