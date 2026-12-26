module

public import Erdos699.NineFinalPairsProof1

/-!
# Column-nine edges and their reusable joint bounds
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.FinalPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def edges : List Edge := [
  (2,7,750365,677301),
  (2,3,840065,676972),
  (2,3,792455,704961),
  (2,5,831785,690751),
  (2,3,820055,699495),
  (2,5,793835,712448),
  (2,3,825575,691393),
  (2,7,849035,672481),
  (2,5,791765,723211),
  (2,5,819365,697465),
  (2,5,801425,708667),
  (2,3,835235,678830),
  (2,3,707585,709918),
  (2,5,851105,681731),
  (2,3,818675,700938),
  (2,5,862835,672092),
  (2,5,789005,724176),
  (2,5,810395,701963)]

def joints : List Joint := [j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12,j13,j14,j15,j16,j17,j18]

theorem verified {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : Holds n edges :=
  (block1 hn hn14)

private theorem noJoint : ∀ r ∈ ([] : List Joint), r.numeric 1000000 475000000 ∧ r.seed.common := by
  simp

private theorem addJoint {q : Joint} {js : List Joint}
    (hq : q.numeric 1000000 475000000 ∧ q.seed.common)
    (hs : ∀ r ∈ js, r.numeric 1000000 475000000 ∧ r.seed.common) :
    ∀ r ∈ q :: js, r.numeric 1000000 475000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨hq, hs⟩

theorem joints_checked : ∀ r ∈ joints, r.numeric 1000000 475000000 ∧ r.seed.common :=
  (addJoint ready1
    (addJoint ready2
    (addJoint ready3
    (addJoint ready4
    (addJoint ready5
    (addJoint ready6
    (addJoint ready7
    (addJoint ready8
    (addJoint ready9
    (addJoint ready10
    (addJoint ready11
    (addJoint ready12
    (addJoint ready13
    (addJoint ready14
    (addJoint ready15
    (addJoint ready16
    (addJoint ready17
    (addJoint ready18
    noJoint))))))))))))))))))

end Erdos699.Peaks.Nine.FinalPairs
