module
public import Erdos699.CubicLabelFifth

/-!
# The extra digit for a prime middle group
-/

@[expose] public section
namespace Erdos699I3.Label

def Extra (B R H k : ℕ) : Prop :=
  B.Prime → R=3 → H*2^k ≡ 2*B+2+2*B^3 [MOD B^4]

theorem extra {n j B R H k A : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ q : ℕ, q.Prime → q ∣ Nat.gcd (n.choose 3) (n.choose j) → q = 2)
    (hn : n=H*2^k) (hM : (n-2)/2=A*B) (hJ : B ∣ j-1)
    (he : 3*(j*(n-j))=(n-1)*R*A) (hb : 23 ≤ B) : Extra B R H k := by
  intro hp hr
  subst R
  have h4 := (i3_constraints hj hjn hg).1
  have ht : n-2=2*(A*B) := by omega
  have hd : B ∣ n-2 := by rw [ht]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hs := i3_second_middle hj hjn hg hd hJ
  have hlt : 2*B+2<n := by nlinarith only [hs,hb]
  have hact := prime_dvd_choose_three hp (by decide : 2 ≤ 2) (by omega) hd (Or.inl (by omega))
  have hnd : ¬B ∣ n.choose j := fun h => (by omega : B ≠ 2) (hg B hp (Nat.dvd_gcd hact h))
  have he' : 2*B*(j*(n-j))=(n-1)*(n-2) := by
    rw [ht]
    have he1 : j*(n-j)=(n-1)*A := by nlinarith only [he]
    rw [he1]
    ring
  rw [← hn]
  exact (lift_middle hp (pow_one B).symm (by omega) hj hjn hlt hnd hd hJ he').1

theorem Extra.digit {B H k T h s v : ℕ} (w : Extra B 3 H k)
    (hp : B.Prime) (ht : k%T=h) (ht0 : 0<T) (hs : 0<s)
    (hperiod : 2^(T*s) ≡ 1 [MOD B^4])
    (hcheck : (((List.range s).map (fun i => T*i+h)).filter
      (fun a => decide (H*2^a ≡ 2*B+2+2*B^3 [MOD B^4]))) = [v]) : k%(T*s)=v := by
  have hh := ((cycle_pow hperiod k).symm.mul_left H).trans (w hp rfl)
  have hm' := Nat.mod_lt k (Nat.mul_pos ht0 hs)
  apply List.mem_singleton.mp
  rw [← hcheck]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k%(T*s)/T,?_,?_⟩,decide_eq_true hh⟩
  · exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul ht0).mpr (by rwa [mul_comm s T]))
  · rw [← ht,← Nat.mod_mod_of_dvd k (dvd_mul_right T s),Nat.div_add_mod]

end Erdos699I3.Label
