module

public import Erdos699.SevenJetGrid

/-!
# A certificate that two interpolation polynomials cannot vanish together

Tables P and Q store the positive and negative parts of the first polynomial.
The second polynomial uses R and S. Affine multipliers produce a combination
with nonnegative coefficients and a strictly positive constant coefficient.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Combo

abbrev Grid := List (List ℤ)
abbrev Affine := ℤ × ℤ × ℤ

def addRow : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x+y) :: addRow xs ys

def addGrid : Grid → Grid → Grid
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => addRow x y :: addGrid xs ys

def scale (c : ℤ) (A : Grid) : Grid := A.map fun r => r.map fun x => c*x

def lift (A : List (List ℕ)) : Grid := A.map fun r => r.map Int.ofNat

def difference (A B : List (List ℕ)) : Grid := addGrid (lift A) (scale (-1) (lift B))

def affine (u : Affine) (A : Grid) : Grid :=
  addGrid (scale u.1 A) (addGrid ([] :: scale u.2.1 A)
    ((scale u.2.2 A).map fun r => 0 :: r))

def combine (P Q R S : List (List ℕ)) (U V : Affine) : Grid :=
  addGrid (affine U (difference P Q)) (affine V (difference R S))

def check (P Q R S : List (List ℕ)) (U V : Affine) : Bool :=
  let A := combine P Q R S U V
  decide (0 < ((A.headD []).headD 0)) && A.all fun r => r.all fun c => decide (0 ≤ c)

private def row (L : List ℤ) (y : ℕ) : ℤ := L.foldr (fun c v => y*v+c) 0

private def val (A : Grid) (x y : ℕ) : ℤ := A.foldr (fun r v => x*v+row r y) 0

private theorem row_add (A B : List ℤ) (y : ℕ) :
    row (addRow A B) y = row A y + row B y := by
  induction A generalizing B with
  | nil => simp [addRow, row]
  | cons c A ih =>
    cases B with
    | nil => simp [addRow, row]
    | cons b B =>
      simp only [addRow, row, List.foldr_cons] at ih ⊢
      rw [ih]
      ring

private theorem val_add (A B : Grid) (x y : ℕ) :
    val (addGrid A B) x y = val A x y + val B x y := by
  induction A generalizing B with
  | nil => simp [addGrid, val]
  | cons c A ih =>
    cases B with
    | nil => simp [addGrid, val]
    | cons b B =>
      simp only [addGrid, val, List.foldr_cons] at ih ⊢
      rw [ih, row_add]
      ring

private theorem val_scale (c : ℤ) (A : Grid) (x y : ℕ) :
    val (scale c A) x y = c * val A x y := by
  have hr (r : List ℤ) : row (r.map fun z => c*z) y = c * row r y := by
    induction r with
    | nil => simp [row]
    | cons b r ih =>
      simp only [row, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih]
      ring
  induction A with
  | nil => simp [val, scale]
  | cons a A ih =>
    simp only [val, scale, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, hr]
    ring

private theorem val_lift (A : List (List ℕ)) (x y : ℕ) :
    val (lift A) x y = (Pack.horner A x y : ℤ) := by
  have hr (r : List ℕ) : row (r.map Int.ofNat) y =
      ((r.foldr (fun c v => y*v+c) 0 : ℕ) : ℤ) := by
    induction r with
    | nil => simp [row]
    | cons b r ih =>
      simp only [row, List.map_cons, List.foldr_cons, Int.natCast_add, Int.natCast_mul] at ih ⊢
      rw [ih]
      rfl
  induction A with
  | nil => simp [val, lift, Pack.horner]
  | cons a A ih =>
    simp only [val, lift, Pack.horner, List.map_cons, List.foldr_cons,
      Int.natCast_add, Int.natCast_mul] at ih ⊢
    rw [ih, hr]

private theorem val_difference (A B : List (List ℕ)) (x y : ℕ) :
    val (difference A B) x y = (Pack.horner A x y : ℤ) - Pack.horner B x y := by
  rw [difference, val_add, val_scale, val_lift, val_lift]
  ring

private theorem val_affine (u : Affine) (A : Grid) (x y : ℕ) :
    val (affine u A) x y = (u.1+x*u.2.1+y*u.2.2)*val A x y := by
  have hx (C : Grid) : val ([] :: C) x y = x * val C x y := by simp [val, row]
  have hy (C : Grid) : val (C.map fun r => 0 :: r) x y = y * val C x y := by
    induction C with
    | nil => simp [val]
    | cons r C ih =>
      simp only [val, row, List.foldr_cons, List.map_cons] at ih ⊢
      rw [ih]
      ring
  rw [affine, val_add, val_add, hx, hy, val_scale, val_scale, val_scale]
  ring

private theorem lower (A : Grid) (x y : ℕ) (h : ∀ r ∈ A, ∀ c ∈ r, 0 ≤ c) :
    (A.headD []).headD 0 ≤ val A x y := by
  have hr (r : List ℤ) (hc : ∀ c ∈ r, 0 ≤ c) :
      0 ≤ r.headD 0 ∧ r.headD 0 ≤ row r y := by
    induction r with
    | nil => simp [row]
    | cons c r ih =>
      obtain ⟨ha,hb⟩ := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
      refine ⟨hc c (by simp), ?_⟩
      change c ≤ (y : ℤ) * row r y + c
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (ha.trans hb))
  induction A with
  | nil => simp [val]
  | cons r A ih =>
    have hu := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hn : 0 ≤ (A.headD []).headD 0 := by
      cases A with
      | nil => simp
      | cons s B => exact (hr s (h s (by simp))).1
    have ht := (hr r (h r (by simp))).2
    change r.headD 0 ≤ (x : ℤ) * val A x y + row r y
    exact ht.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hn.trans hu)))

theorem nonzero {P Q R S : List (List ℕ)} {U V : Affine} (hc : check P Q R S U V = true)
    (x y : ℕ) :
    ((Pack.horner P x y : ℤ) - Pack.horner Q x y ≠ 0) ∨
    ((Pack.horner R x y : ℤ) - Pack.horner S x y ≠ 0) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hp := lt_of_lt_of_le hc.1 (lower _ x y hc.2)
  rw [combine, val_add, val_affine, val_affine, val_difference, val_difference] at hp
  by_contra! h
  rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hp
  exact (lt_irrefl _) hp

end Erdos699.Seven.Jet.Combo
