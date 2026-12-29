module

public import Erdos699.EightHighRows

/-! # Checking a moment lookup two entries at a time -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide
set_option Elab.async false
set_option maxHeartbeats 1200000

def maxEntry (q e : ℕ) := (e+2*q+1)/2+1

def testPrefix (q t n d e : ℕ) (p : Row → Bool) (x y : ℕ) : Bool :=
  if x+y ≤ d ∧ used x+used y ≤ n ∧ extra q x+extra q y ≤ e then
    (words q t (n-used x-used y) (d-x-y) (e-extra q x-extra q y)).all fun xs =>
      p (decode (x::y::xs))
  else true

theorem prefix_sound {q t n d e : ℕ} {p : Row → Bool}
    (hall : (List.range (maxEntry q e)).all (fun x =>
      (List.range (maxEntry q e)).all (testPrefix q t n d e p x)) = true)
    {xs : List ℕ} (h : xs ∈ words q (t+2) n d e) : p (decode xs) = true := by
  rw [words] at h
  split at h
  · obtain ⟨x,hx,hw⟩ := List.mem_flatMap.mp h
    split at hw
    · next hxe =>
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hw
      rw [words] at hy
      split at hy
      · obtain ⟨y,hy2,hz⟩ := List.mem_flatMap.mp hy
        split at hz
        · next hye =>
          obtain ⟨zs,hz2,rfl⟩ := List.mem_map.mp hz
          rw [List.mem_range] at hx hy2
          unfold maxEntry at hall
          have hp := List.all_eq_true.mp (List.all_eq_true.mp hall x
            (List.mem_range.mpr (by omega))) y (List.mem_range.mpr (by omega))
          rw [testPrefix,ite_eq_left (by omega)] at hp
          exact List.all_eq_true.mp hp zs hz2
        contradiction
      contradiction
    contradiction
  contradiction

theorem lookup_prefix {d t n s : ℕ} {p : Row → Bool}
    (hall : let q := threshold d
            let e := base q d n + s
            (List.range (maxEntry q e)).all (fun x =>
             (List.range (maxEntry q e)).all (testPrefix q t n d e p x)) = true)
    {r : Row} (ht : t+1 < 8) (h : OnRow d (t+1) n s r) : p r = true := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp (mem_row ht h)
  exact prefix_sound hall hx

end Erdos699.Peaks.Eight.Quint.Geo.High
