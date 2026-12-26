module

public import Erdos699.NinePairBoundsProof1
public import Erdos699.NinePairBoundsProof2
public import Erdos699.NinePairBoundsProof3

/-!
# Column-nine edges and their reusable joint bounds
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PairBounds

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def edges : List Edge := [
  (2,3,872612,683272),
  (2,3,902612,617533),
  (2,5,885112,639951),
  (5,7,787612,682979),
  (3,5,875112,513939),
  (3,5,822612,565526),
  (3,5,677612,774780),
  (2,3,632612,911987),
  (5,7,625112,755098),
  (3,5,702612,729019),
  (3,5,860112,528407),
  (3,5,797612,621239),
  (2,3,642612,892273),
  (5,7,567612,861464),
  (5,7,737612,731078),
  (3,5,815112,612926),
  (3,5,810112,615301),
  (2,3,852612,690509),
  (2,5,800112,714513),
  (2,3,837612,707622),
  (2,5,827612,699956),
  (2,3,842612,705876),
  (2,5,835112,697474),
  (2,3,880112,677164),
  (2,3,832612,709368),
  (2,3,845112,704508),
  (2,5,820112,704908),
  (2,3,847612,693147),
  (3,5,710112,723123),
  (3,5,705112,725017),
  (2,5,805112,713065),
  (5,7,555112,864966),
  (2,3,835112,708495),
  (5,7,535112,878824),
  (2,7,645112,891587),
  (3,5,862612,520884),
  (5,7,490112,908023),
  (2,3,645112,886034),
  (5,7,572612,853330),
  (2,3,875112,682904),
  (3,5,812612,614113),
  (2,3,867612,685087),
  (3,5,805112,617676),
  (3,5,800112,620052),
  (5,7,732612,738965),
  (5,7,570112,856485),
  (5,7,580112,851407),
  (3,5,682612,762769),
  (2,5,747612,743221),
  (5,7,795112,680245),
  (3,5,660112,809610),
  (2,5,720112,794565),
  (3,5,817612,611738),
  (5,7,745112,728342),
  (3,5,685112,761390),
  (2,5,750112,742362),
  (3,5,675112,780785),
  (3,5,652612,827467),
  (2,5,692612,863798),
  (2,5,647612,880894)]

def joints : List Joint := [j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12,j13,j14,j15,j16,j17,j18,j19,j20,j21,j22,j23,j24,j25,j26,j27,j28,j29,j30,j31,j32,j33,j34,j35,j36,j37,j38,j39,j40,j41,j42,j43,j44,j45,j46,j47,j48,j49,j50,j51,j52,j53,j54,j55,j56,j57,j58,j59,j60]

theorem verified {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Holds n edges :=
  (holds_append (block1 hn hn14)
    (holds_append (block2 hn hn14)
    (block3 hn hn14)))

private theorem noJoint : ∀ r ∈ ([] : List Joint), r.numeric 1000000 100000000 ∧ r.seed.common := by
  simp

private theorem addJoint {q : Joint} {js : List Joint}
    (hq : q.numeric 1000000 100000000 ∧ q.seed.common)
    (hs : ∀ r ∈ js, r.numeric 1000000 100000000 ∧ r.seed.common) :
    ∀ r ∈ q :: js, r.numeric 1000000 100000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨hq, hs⟩

theorem joints_checked : ∀ r ∈ joints, r.numeric 1000000 100000000 ∧ r.seed.common :=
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
    (addJoint ready19
    (addJoint ready20
    (addJoint ready21
    (addJoint ready22
    (addJoint ready23
    (addJoint ready24
    (addJoint ready25
    (addJoint ready26
    (addJoint ready27
    (addJoint ready28
    (addJoint ready29
    (addJoint ready30
    (addJoint ready31
    (addJoint ready32
    (addJoint ready33
    (addJoint ready34
    (addJoint ready35
    (addJoint ready36
    (addJoint ready37
    (addJoint ready38
    (addJoint ready39
    (addJoint ready40
    (addJoint ready41
    (addJoint ready42
    (addJoint ready43
    (addJoint ready44
    (addJoint ready45
    (addJoint ready46
    (addJoint ready47
    (addJoint ready48
    (addJoint ready49
    (addJoint ready50
    (addJoint ready51
    (addJoint ready52
    (addJoint ready53
    (addJoint ready54
    (addJoint ready55
    (addJoint ready56
    (addJoint ready57
    (addJoint ready58
    (addJoint ready59
    (addJoint ready60
    noJoint))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Erdos699.Peaks.Nine.PairBounds
