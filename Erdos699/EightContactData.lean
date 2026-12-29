module

public import Erdos699.EightContactLimit
public import Erdos699.EightPeakRange5102

/-!
# Contact bounds combined with simultaneous upper estimates for 5102

The section orders are listed in the order 5, 1, 0, 2 matching the
coordinates for the primes 2, 3, 5, 7 in the level vector.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Nine Nine.Combine ProductTree PeakBoundary

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

structure ContactData (d H : ℕ) (x m : Quad) : Prop where
  ca : ContactLimit d 5 m.a x.a H
  cb : ContactLimit d 1 m.b x.b H
  cc : ContactLimit d 0 m.c x.c H
  cd : ContactLimit d 2 m.d x.d H
  cut₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d
  cut₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d
  h1 : 182999683 ≤ Quad.dot ⟨33,77,91,58⟩ x
  h2 : 265999545 ≤ Quad.dot ⟨55,116,110,101⟩ x
  hv : Valid fullTable x
  hx : x.LE ⟨800899,820199,833899,844599⟩

theorem contactData {n d H : ℕ} {w m : Quad}
    (hin : JointSlots.Input n w) (hn : 2^500000000 ≤ n)
    (h1 : 182999683 ≤ Quad.dot ⟨33,77,91,58⟩ (levels n))
    (h2 : 265999545 ≤ Quad.dot ⟨55,116,110,101⟩ (levels n))
    (ca : ContactLimit d 5 m.a (levels n).a H)
    (cb : ContactLimit d 1 m.b (levels n).b H)
    (cc : ContactLimit d 0 m.c (levels n).c H)
    (cd : ContactLimit d 2 m.d (levels n).d H)
    (cut₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d)
    (cut₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d) :
    ContactData d H (levels n) m :=
  ⟨ca,cb,cc,cd,cut₁,cut₂,h1,h2,full_valid hin hn,
    (range5102 hin hn ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩ h1 h2).2.1⟩

variable {d t S ℓ H : ℕ} {x m : Quad}

theorem ContactLimit.weaken (h : ContactLimit d t S ℓ 3000) :
    ContactLimit d t S ℓ 4100 := by
  intro K b e hk hk' hb hb' _ hg he
  apply h K b e hk hk' hb hb' (by omega) _ he
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (by decide : 3000+25 ≤ 4100+25)) _) hg

theorem ContactData.weaken (h : ContactData d 3000 x m) : ContactData d 4100 x m :=
  ⟨h.ca.weaken,h.cb.weaken,h.cc.weaken,h.cd.weaken,h.cut₁,h.cut₂,h.h1,h.h2,h.hv,h.hx⟩

theorem ContactData.exclude (h : ContactData d H x m) (i : ℕ) (u : Quad)
    (hi : (fetch fullTable i).C ≤ (fetch fullTable i).value u) (hu : u.LE x) : False := by
  have hl : (fetch fullTable i).value u ≤ (fetch fullTable i).value x := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (min_le_min (Nat.mul_le_mul_left _ hu.1) le_rfl)
      (min_le_min (Nat.mul_le_mul_left _ hu.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.2) le_rfl)
  exact Nat.not_lt_of_ge (hi.trans hl) (valid_fetch h.hv i)

theorem ContactData.exclude147 (h : ContactData d H x m)
    (ha : 611204 ≤ x.a) (hb : 746800 ≤ x.b) (hd : 838870 ≤ x.d) : False := by
  have ha' : x.a < 666231 := by
    by_contra! hn
    exact h.exclude 78 ⟨666231,746800,0,0⟩ (by decide +kernel)
      ⟨hn,hb,Nat.zero_le _,Nat.zero_le _⟩
  have hb' : x.b < 774316 := by
    by_contra! hn
    exact h.exclude 93 ⟨611204,774316,0,838870⟩ (by decide +kernel)
      ⟨ha,hn,Nat.zero_le _,hd⟩
  have hc' : x.c < 574320 := by
    by_contra! hn
    exact h.exclude 82 ⟨0,0,574320,837201⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hn,Nat.le_trans (by decide : 837201 ≤ 838870) hd⟩
  have hd' : x.d ≤ 844599 := h.hx.2.2.2
  have h1 := h.h1
  simp only [Quad.dot] at h1
  omega

end Erdos699.Peaks.Eight.Quint.Geo
