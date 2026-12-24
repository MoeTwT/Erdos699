module

public import Erdos699.CubicInertTwist
public import Erdos699.CubicOddDiscriminants
public import Erdos699.CubicDyadicFamilies

/-!
# Excluding 229 times arbitrary powers of four and five

For a positive even exponent of five the cover equation controls all
powers of five in the last Hessian coefficient. For an odd exponent
the discriminant descends to 1145, which lies in the split gap.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem residue_five (r : ℕ) : (1145*(5^r)^2)%4=1 := by
  have h : 1145*(5^r)^2 ≡ 1* (1^r)^2 [MOD 4] :=
    (show 1145 ≡ 1 [MOD 4] by decide).mul (((show 5 ≡ 1 [MOD 4] by decide).pow r).pow 2)
  change 1145*(5^r)^2%4=1*(1^r)^2%4 at h
  simpa using h

private theorem no_1145 (f : Binary) {r : ℕ} (hv : f.Valid)
    (hd : f.disc=(1145:ℤ)*(5^r)^2) : False := by
  induction r using Nat.strong_induction_on generalizing f with
  | ind r ih =>
    cases r with
    | zero =>
      have hd' : f.disc=((1145:ℕ):ℤ) := by simpa using hd
      have := f.split_gap hv hd' (by decide) (by decide) (by decide)
      omega
    | succ r =>
      have hs : f.disc=((1145*(5^r)^2:ℕ):ℤ)*((5:ℕ):ℤ)^2 := by
        rw [hd,pow_succ]
        push_cast
        ring
      rcases f.step hv (by decide : Nat.Prime 5) (by decide) hs
          (dvd_mul_of_dvd_left (by decide : 5 ∣ 1145) _) (by omega)
          (Or.inr (residue_five r)) with ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
      · exact ih r (by omega) g hg (by push_cast at hgd; exact hgd)
      cases r with
      | zero => norm_num at hgd; omega
      | succ r =>
        apply ih r (by omega) g hg
        apply mul_left_cancel₀ (show ((5:ℕ):ℤ)^2 ≠ 0 by decide)
        rw [← hgd,pow_succ]
        push_cast
        ring

/-- An unrestricted two-parameter family. All the hypotheses are supplied
by the normalized cubic, its cover and its two square conditions. -/
theorem exclude_229_all_five (f : Binary) {a e k r d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 229*4^k*5^r := by
  intro hx
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,pow_add,← sq] at hx
    rcases Nat.eq_zero_or_pos s with h|h
    · exact f.exclude_229_family hv hd ha ht h8 hq hp (k:=k) (by simpa [h] using hx)
    exact f.exclude_229_five hv hd D hd' he hz h hx
  have h4 : (4:ℕ)^k=(2^k)^2 := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  have hx' : e=1145*(5^s)^2*(2^k)^2 := by
    rw [hx,hs,pow_succ,two_mul,pow_add,h4]
    ring
  have hd₀ : f.disc=((1145*(5^s)^2:ℕ):ℤ)*((2^k:ℕ):ℤ)^2 := by
    rw [hd,hx']
    push_cast
    rfl
  have hco : IsCoprime ((2^k:ℕ):ℤ) f.C := by
    push_cast
    exact (f.coprime_two hv.1 hv.2.1).pow_left
  obtain ⟨g,hgd,hgc,hg8,hgn,-,-⟩ :=
    f.descend (show 0<2^k by positivity) hd₀ (Or.inr (residue_five s)) hco hv.1 hv.2.1 hv.2.2
  push_cast at hgd
  exact no_1145 g ⟨hgc,hg8,hgn⟩ hgd

end Erdos699I3.Hessian.Binary
