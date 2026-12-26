module

public import Erdos699.SevenFloorPacked

/-!
# Correctness of packed certificates for rational floor inequalities
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
namespace Packed
open Series Sweep

private theorem weights_eq {Q : ℕ} (hQ : 1 < Q) (n s u v : ℕ) (L : List Term) :
    weights Q n s u v L * geom Q n ≡ encode Q n (fun i => floors L ((s+i)*u) v) [MOD Q^n] := by
  induction L with
  | nil => simp [weights, encode, floors, Nat.ModEq]
  | cons e L ih =>
    change (e.w * jumpsFrom Q n s (e.a*u) (e.b*v) + weights Q n s u v L) * geom Q n ≡
      encode Q n (fun i => e.w*(e.a*((s+i)*u)/(e.b*v)) + floors L ((s+i)*u) v) [MOD Q^n]
    rw [add_mul, mul_assoc, ← enc_add, ← enc_mul]
    simp only [show ∀ i, e.a * ((s+i)*u) = e.a*u*(s+i) by intro i; ac_rfl]
    exact ((jumpsFrom_eq hQ n s _ _).mul_left _).add ih

private theorem charges_eq {Q u : ℕ} (hQ : 1 < Q) (hu : 0 < u)
    (n s v : ℕ) (C : List Tail) :
    charges Q n s u v C * geom Q n ≡ encode Q n (fun i => costs C ((s+i)*u) v) [MOD Q^n] := by
  induction C with
  | nil => simp [charges, encode, costs, Nat.ModEq]
  | cons e C ih =>
    let t := (e.c*v+(u-1))/u - s
    change (e.w * pulse Q n t + charges Q n s u v C) * geom Q n ≡
      encode Q n (fun i => (if e.c*v ≤ (s+i)*u then e.w else 0) + costs C ((s+i)*u) v) [MOD Q^n]
    rw [add_mul, mul_assoc, ← enc_add]
    apply Nat.ModEq.add _ ih
    apply ((((pulse_eq Q n t).mul_right _).trans (delay hQ n t)).mul_left e.w).trans
    unfold Nat.ModEq
    apply congrArg (· % Q^n)
    rw [enc_mul]
    apply enc_congr
    intro i _
    have he : t ≤ i ↔ e.c*v ≤ (s+i)*u := by
      rw [Nat.sub_le_iff_le_add, Nat.add_comm i, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hu, Nat.succ_mul]
      omega
    simp [he]

private theorem floors_le (L : List Term) {m n : ℕ} (hm : m ≤ n) (v : ℕ) :
    floors L m v ≤ floors L n v := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ <| Nat.div_le_div_right
      (Nat.mul_le_mul_left _ hm)) ih

private theorem costs_le (C : List Tail) (m v : ℕ) :
    costs C m v ≤ (C.map Tail.w).sum := by
  induction C with
  | nil => exact le_rfl
  | cons e C ih =>
    refine Nat.add_le_add (show (if e.c*v ≤ m then e.w else 0) ≤ e.w from ?_) ih
    split <;> omega

def Covered (P B : List Term) (C : List Tail) (x y z d u v s t : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∀ i, s ≤ i → i < t → atPoint P B C x y z d (i*u) v = true

theorem join {P B : List Term} {C : List Tail} {x y z d u v s m t : ℕ}
    (h1 : Covered P B C x y z d u v s m) (h2 : Covered P B C x y z d u v m t) :
    Covered P B C x y z d u v s t := by
  refine ⟨h1.1, h1.2.1, fun i hi hj => ?_⟩
  rcases lt_or_ge i m with h | h
  · exact h1.2.2 i hi h
  · exact h2.2.2 i h hj

theorem window_sound {P B : List Term} {C : List Tail} {x y z d w u v s t : ℕ}
    (h : window P B C x y z d w u v s t = true) : Covered P B C x y z d u v s t := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu, hv⟩, hP⟩, hB⟩, hX⟩, hY⟩, hm⟩ := h
  refine ⟨hu, hv, fun a ha hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hle (j : ℕ) (hj : j < n) : (s+j)*u ≤ t*u :=
    Nat.mul_le_mul_right u (by unfold n at hj; omega)
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hR := (weights_eq hQ n s u v B).add (charges_eq hQ hu n s v C)
  rw [← add_mul, enc_add] at hR
  have hA := (weights_eq hQ n s u v (phases x y z)).add_right (2 * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n 2, enc_add] at hA
  have hS := jumpsFrom_eq hQ n s u v
  simp only [show ∀ i, u*i = i*u by exact Nat.mul_comm u] at hS
  have he := masks_le (d:=d) (weights_eq hQ n s u v P) hR hA hS
    (fun j hj => (floors_le P (hle j hj) v).trans_lt hP)
    (fun j hj => (Nat.add_le_add_right (Nat.add_le_add
      (floors_le B (hle j hj) v) (costs_le C _ _)) d).trans_lt hB)
    (fun j hj => (Nat.add_le_add_right
      (floors_le _ (hle j hj) v) 2).trans_lt hX)
    (fun j hj => (Nat.div_le_div_right (hle j hj)).trans_lt hY) hm hn
  simp only [atPoint, decide_eq_true_eq]
  simpa only [phases, samples, floors, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    one_mul, add_zero, add_assoc] using he

private theorem cross_div {a b m n : ℕ} (hb : 0 < b) (hn : 0 < n) (h : a*n = m*b) :
    a/b = m/n := by
  rw [← Nat.mul_div_mul_right a b hn, h, mul_comm b n, Nat.mul_div_mul_right _ _ hb]

private theorem cross_val {a b m n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : a*n = m*b) (c d : ℕ) :
    c*a/(d*b) = c*m/(d*n) := by
  by_cases hd : d = 0
  · simp [hd]
  apply cross_div (Nat.mul_pos (Nat.pos_of_ne_zero hd) hb)
    (Nat.mul_pos (Nat.pos_of_ne_zero hd) hn)
  calc
    _ = c*d*(a*n) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

private theorem cross_point {P B : List Term} {C : List Tail} {x y z d a b m n : ℕ}
    (hb : 0 < b) (hn : 0 < n) (h : a*n = m*b) :
    atPoint P B C x y z d a b = atPoint P B C x y z d m n := by
  have hf (L : List Term) : floors L a b = floors L m n := by
    simp only [floors, cross_val hb hn h]
  have hc : costs C a b = costs C m n := by
    have ht (c : ℕ) : c*b ≤ a ↔ c*n ≤ m := by
      rw [← Nat.mul_le_mul_right_iff hn, h, mul_right_comm, Nat.mul_le_mul_right_iff hb]
    simp only [costs, ht]
  simp only [atPoint, hf, hc, cross_val hb hn h, cross_div hb hn h]

def Complete (P B : List Term) (C : List Tail) (x y z d : ℕ) (dirs : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ dirs, Covered P B C x y z d p.1 p.2 0 (last C*p.2/p.1+1)

theorem nil {P B : List Term} {C : List Tail} {x y z d : ℕ} :
    Complete P B C x y z d [] := by simp [Complete]

theorem cons {P B : List Term} {C : List Tail} {x y z d u v : ℕ} {dirs : List (ℕ × ℕ)}
    (h : Covered P B C x y z d u v 0 (last C*v/u+1)) (ht : Complete P B C x y z d dirs) :
    Complete P B C x y z d ((u,v)::dirs) := by
  rw [Complete, List.forall_mem_cons]
  exact ⟨h, ht⟩

theorem of_windows {P B : List Term} {C : List Tail} {x y z d : ℕ} {dirs : List (ℕ × ℕ)}
    (ht : ready P B C x y z d dirs = true) (hdirs : Complete P B C x y z d dirs) :
    test P B C x y z d = true := by
  simp only [ready, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨h, hcov⟩ := ht
  simp only [test, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h, fun e he => ?_⟩
  have h := hcov e he
  simp only [covers, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
  simp only [checks, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
  by_cases ha : e.a = 0
  · exact Or.inl ha
  right
  obtain ⟨⟨u,v⟩, hp, k, hk⟩ := h.resolve_left ha
  change e.b*v = e.a*u*k at hk
  obtain ⟨hu, hv, hf⟩ := hdirs (u,v) hp
  intro i hi
  have hmul : i*e.b ≤ e.a*last C :=
    (Nat.mul_le_mul_right e.b (Nat.le_of_lt_succ (List.mem_range.mp hi))).trans
      (Nat.div_mul_le_self _ _)
  have hc : i*e.b*v = i*k*u*e.a := by rw [mul_assoc, hk]; ac_rfl
  rw [cross_point (Nat.pos_of_ne_zero ha) hv hc]
  apply hf _ (Nat.zero_le _)
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hu).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ha)
  rw [← hc]
  change i*e.b*v ≤ last C*v*e.a
  exact (Nat.mul_le_mul_right v hmul).trans_eq (by ac_rfl)

theorem sound {P B : List Term} {C : List Tail} {x y z d w : ℕ} {dirs : List (ℕ × ℕ)}
    (ht : check P B C x y z d w dirs = true) : test P B C x y z d = true := by
  rw [check, Bool.and_eq_true, List.all_eq_true] at ht
  exact of_windows ht.1 fun p hp => window_sound (ht.2 p hp)

theorem sweep {P B : List Term} {C : List Tail} {x y z d w r q : ℕ} {dirs : List (ℕ × ℕ)}
    (ht : check P B C x y z d w dirs = true) (hq : 1 < q) :
    floors P ((x+y+z)*r) q ≤ floors B ((x+y+z)*r) q + costs C ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q :=
  Analytic.sweep (sound ht) hq

end Packed
end Erdos699.Seven.Analytic
