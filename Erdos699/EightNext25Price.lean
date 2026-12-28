module

public import Erdos699.EightSix2061Four

/-!
# Integer costs and forbidden corners for the poles 0, 125 and 128

Here u and v are the multiplicities of the pairs meeting zero, divided
by the common scale. Only the levels at 2 and 5 can change this cost.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Nine Nine.Combine Six2061

def price25 (u v k h a c : ℕ) : ℕ :=
  Six2061.peak (u*4852030267 - (h*1000)*a) (k*4852030260) +
  Six2061.peak (v*4828313739 - (h*1000)*c) (k*4828313736)

theorem price25_anti {u v k h a c a' c' : ℕ} (hk : 0 < k)
    (ha : a ≤ a') (hc : c ≤ c') :
    price25 u v k h a' c' ≤ price25 u v k h a c := by
  unfold price25
  exact Nat.add_le_add
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ha) _))
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc) _))

def cornerRow25 (t : Quad) : Row := ⟨⟨1,0,1,0⟩,t,t.a+t.c⟩

theorem price25_corner_valid {x t : Quad} {u v k h C : ℕ} (hk : 0 < k)
    (hw : C ≤ price25 u v k h x.a x.c)
    (ht : price25 u v k h t.a t.c < C) : (cornerRow25 t).holds x := by
  simp only [cornerRow25, Row.holds, Row.value, one_mul, zero_mul, Nat.zero_min, Nat.add_zero]
  by_contra! h'
  have ha : t.a ≤ x.a := by omega
  have hc : t.c ≤ x.c := by omega
  exact (not_lt_of_ge (hw.trans (price25_anti hk ha hc))) ht

theorem price25_corners_valid {x : Quad} {u v k h C : ℕ} {ts : List Quad} (hk : 0 < k)
    (hw : C ≤ price25 u v k h x.a x.c)
    (ht : ts.all (fun t => decide (price25 u v k h t.a t.c < C)) = true) :
    ProductTree.Valid (ts.map cornerRow25) x := by
  intro r hr
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hr
  exact price25_corner_valid hk hw (of_decide_eq_true (List.all_eq_true.mp ht t hm))

theorem cut25 {x : Quad} {u v k h C a c : ℕ} (hk : 0 < k)
    (hw : C ≤ price25 u v k h x.a x.c)
    (ht : price25 u v k h a c < C) :
    (Row.mk ⟨1,0,1,0⟩ ⟨a,0,c,0⟩ (a+c)).holds x :=
  price25_corner_valid (t:=⟨a,0,c,0⟩) hk hw ht

end Erdos699.Peaks.Eight.Hk.Next25
