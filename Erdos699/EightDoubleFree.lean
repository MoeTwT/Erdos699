module

public import Erdos699.EightDoubleRows

/-! # Restrictions on each of the four full vertical sections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def Row.singles (r : Row) : ℕ :=
  (if r.a = 1 then 1 else 0) + (if r.b = 1 then 1 else 0) +
  (if r.c = 1 then 1 else 0) + (if r.d = 1 then 1 else 0) +
  (if r.e = 1 then 1 else 0) + (if r.f = 1 then 1 else 0) +
  (if r.g = 1 then 1 else 0) + (if r.h = 1 then 1 else 0)

def allowedRow (t d : ℕ) (r : Row) : Prop :=
  r.total = d ∧ (∀ i, t < i → i < 8 → r.get i = 0) ∧ 2 ≤ r.count ∧ (d = 9 → r.singles = 0)

def freeRows (t d : ℕ) : List Row :=
  (rows t d).filter fun r => decide (2 ≤ r.count) && (d != 9 || r.singles == 0)

theorem mem_freeRows {r : Row} {t d : ℕ} (ht : t < 8) (hr : allowedRow t d r) :
    r ∈ freeRows t d := by
  refine List.mem_filter.mpr ⟨mem_rows ht hr.1 hr.2.1, ?_⟩
  by_cases h : d = 9
  · simp [hr.2.2.1, h, hr.2.2.2 h]
  simp [hr.2.2.1, h]

def rowKey (r : Row) : ℕ := 512*r.first + r.second

end Erdos699.Peaks.Eight.Quint.Wide
