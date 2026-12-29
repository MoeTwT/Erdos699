module

public import Erdos699.EightLineCover118

/-!
# One line cover for all choices above the same four free rows

In the list of 118 supports, 106 have a unique free part. The other
twelve occur in pairs. For each of the six pairs use a single cover
of the union, so the choice of lines depends only on the free rows.
The test below verifies containment and all incidences in the kernel.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LineCover

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def extended : List Certificate := [
  entry [0,10,11,20,31,32,41,43,44,53,61,63,64,65,70,73,74,77] 2 [4477,3244,2070,4365,4161,5364,6465,6373,7477,6374],
  entry [0,10,11,22,31,32,40,41,43,52,61,62,63,65,70,73,74,77] 2 [4070,3140,2277,4161,4365,5262,6374,6365,7477,6373],
  entry [0,10,22,30,31,41,42,43,52,53,60,63,64,65,72,73,76,77] 2 [3060,2277,5272,5364,3141,5263,6465,7677,6576,6373],
  entry [0,10,22,31,32,33,43,44,51,54,60,62,63,64,70,72,73,74] 1 [3151,3344,7374,4354,6364],
  entry [0,11,20,30,31,32,40,41,51,54,62,63,64,66,73,74,75,77] 1 [3254,3040,7577,4151,6466],
  entry [0,11,20,32,33,41,42,43,52,53,61,62,63,66,70,71,74,75] 2 [3366,2070,5375,5262,3243,5363,6366,7475,6171,6374]]

def freePart (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  R.filter fun p => p.1 == 3 || p.1 == 4 || p.1 == 6 || p.1 == 7

def chooseCover (F : List (ℕ × ℕ)) : Certificate :=
  ((extended ++ given).find? (fun c => freePart c.points == F)).getD ⟨[],0,[]⟩

private def compatible (R : List (ℕ × ℕ)) : Bool :=
  let c := chooseCover (freePart R)
  c.check && R.all (fun p => c.points.contains p)

private theorem checked_extensions : givenSupports.all compatible = true := by
  decide +kernel

theorem chosen_cover {R : List (ℕ × ℕ)} (h : R ∈ givenSupports) :
    (chooseCover (freePart R)).check = true ∧
    ∀ p ∈ R, p ∈ (chooseCover (freePart R)).points := by
  have hc := List.all_eq_true.mp checked_extensions R h
  simpa only [compatible, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] using hc

theorem extended_checked : extended.length = 6 ∧
    ∀ c ∈ extended, c.points.length = 18 ∧ c.points.Nodup ∧ c.check = true := by
  decide +kernel

end Erdos699.Peaks.Eight.LineCover
