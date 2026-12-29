module

public import Erdos699.EightSoloTest

/-!
# Enumerating monic sections with prescribed first and second moments

After fixing the first two sections, both remaining root sums are fixed.
The last pair sum is fixed by the third section. All equalities used for
the grouping are in the natural numbers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def sorted (t : ℕ) (R : Roots) : Prop :=
  R.a ≤ R.b ∧ R.b ≤ R.c ∧ R.c ≤ R.d ∧ R.d ≤ t ∧ R.a < R.d

def rows (t : ℕ) : List Roots :=
  (List.range (t+1)).flatMap fun d =>
  (List.range (d+1)).flatMap fun c =>
  (List.range (c+1)).flatMap fun b =>
  (List.range (b+1)).flatMap fun a =>
    if a < d then [⟨a,b,c,d⟩] else []

theorem mem_rows {t : ℕ} {R : Roots} (h : sorted t R) : R ∈ rows t := by
  obtain ⟨a,b,c,d⟩ := R
  change a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ t ∧ a < d at h
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨c,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨a,List.mem_range.mpr (by omega),by simp [h.2.2.2.2]⟩⟩⟩⟩

def group (t k : ℕ) : List Roots := (rows t).filter fun r => r.total == k

def test (A B C D : Roots) : Bool :=
  let n := A.count+B.count+C.count+D.count
  D.pair+2*B.pair != A.pair+2*C.pair || n < 13 || !passes A B C D

def scan (A : Roots) : Bool :=
  (rows 4).all fun B =>
  (group 6 (3*B.total-2*A.total)).all fun C =>
  (group 7 (4*B.total-3*A.total)).all fun D =>
    test A B C D

theorem apply_scan {A B C D : Roots} (h : scan A = true)
    (hb : sorted 4 B) (hc : sorted 6 C) (hd : sorted 7 D)
    (hlo : 13 ≤ A.count+B.count+C.count+D.count)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D = false := by
  have hC : C ∈ group 6 (3*B.total-2*A.total) :=
    List.mem_filter.mpr ⟨mem_rows hc,beq_iff_eq.mpr (by omega)⟩
  have hD : D ∈ group 7 (4*B.total-3*A.total) :=
    List.mem_filter.mpr ⟨mem_rows hd,beq_iff_eq.mpr (by omega)⟩
  have hh : test A B C D = true := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ (mem_rows hb)) _ hC) _ hD
  simpa [test,hp,not_lt.mpr hlo] using hh

end Erdos699.Peaks.Eight.Solo.Search
