module

public import Erdos699.CubicValuation

/-!
# Short modular certificates for the quintic cases

Every exponent of two is handled via its residue class. The Boolean
checks certify a full period, or every possible residue of one variable
of a polynomial modulo a particular auxiliary modulus.
-/

@[expose] public section
namespace Erdos699I3.Quintic
set_option maxRecDepth 20000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 2000000

private lemma periodic {p P : ℕ} (hp : 2^P ≡ 1 [MOD p]) (k : ℕ) :
    2^k ≡ 2^(k%P) [MOD p] := by
  calc
    2^k = 2^(k%P+P*(k/P)) := by rw [Nat.mod_add_div]
    _ = 2^(k%P)*(2^P)^(k/P) := by rw [pow_add, pow_mul]
    _ ≡ 2^(k%P)*1^(k/P) [MOD p] := (hp.pow _).mul_left _
    _ = _ := by simp

theorem row_mod {p P n h u b r : ℕ} (he : n = 2^h*u) (hh : h ≡ b [MOD P])
    (hp : 2^P ≡ 1 [MOD p]) (hr : 2^b*u ≡ r [MOD p]) : n ≡ r [MOD p] := by
  have ht := periodic hp h
  rw [show h%P = b%P from hh] at ht
  rw [he]
  exact ((ht.trans (periodic hp b).symm).mul_right u).trans hr

private lemma period_test {p P : ℕ} (hp : 2^P ≡ 1 [MOD p]) (hP : 0 < P) (hp' : 1 < p)
    (hc : (List.range P).all (fun t => (2^t % p != 1) || (t == 0)) = true)
    {h : ℕ} (hh : 2^h ≡ 1 [MOD p]) : P ∣ h := by
  have h0 := (periodic hp h).symm.trans hh
  change 2^(h%P)%p = 1%p at h0
  rw [Nat.mod_eq_of_lt hp'] at h0
  have h1 := List.all_eq_true.mp hc (h%P) (List.mem_range.mpr (Nat.mod_lt h hP))
  simp only [h0, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
  exact Nat.dvd_of_mod_eq_zero h1

private lemma period625 {h : ℕ} (hh : 2^h ≡ 1 [MOD 625]) : 500 ∣ h := by
  exact period_test (by decide) (by decide) (by decide) (by decide +kernel) hh

private lemma period3125 {h : ℕ} (hh : 2^h ≡ 1 [MOD 3125]) : 2500 ∣ h := by
  exact period_test (by decide) (by decide) (by decide) (by decide +kernel) hh

private lemma mul_shift {p b u s r h n : ℕ} (he : n = 2^h*u) (hn : n ≡ r [MOD p])
    (hs : r*s ≡ 1 [MOD p]) (hb : 2^b ≡ u*s [MOD p]) : 2^(h+b) ≡ 1 [MOD p] := by
  rw [pow_add]
  rw [he] at hn
  have hh := (hn.mul_right s).trans hs
  rw [mul_assoc] at hh
  exact (hb.mul_left _).trans hh

theorem log625 {n h u r b s : ℕ} (he : n = 2^h*u) (hn : n ≡ r [MOD 625])
    (hs : r*s ≡ 1 [MOD 625]) (hb : 2^(500-b) ≡ u*s [MOD 625])
    (hle : b ≤ 500) : h ≡ b [MOD 500] := by
  have hd := period625 (mul_shift he hn hs hb)
  unfold Nat.ModEq
  omega

theorem log3125 {n h u r b s : ℕ} (he : n = 2^h*u) (hn : n ≡ r [MOD 3125])
    (hs : r*s ≡ 1 [MOD 3125]) (hb : 2^(2500-b) ≡ u*s [MOD 3125])
    (hle : b ≤ 2500) : h ≡ b [MOD 2500] := by
  have hd := period3125 (mul_shift he hn hs hb)
  unfold Nat.ModEq
  omega

theorem refine_period {P h b l : ℕ} (hh : h ≡ b [MOD P]) (hb : b < P) (hl : 0 < l) :
    ∃ i : ℕ, i < l ∧ h ≡ b+P*i [MOD P*l] := by
  refine ⟨(h/P)%l, Nat.mod_lt _ hl, ?_⟩
  have he : b + P*(h/P) = h := by
    have ht : h%P = b := (show h%P = b%P from hh).trans (Nat.mod_eq_of_lt hb)
    rw [← ht, Nat.mod_add_div]
  have hr := (((Nat.mod_modEq (h/P) l).symm.mul_left' P).add_left b)
  rwa [he] at hr

def blocked (p a b c d e f : ℕ) : Bool :=
  (List.range p).all (fun t => (((((a*t+b)*t+c)*t+d)*t+e)*t+f) % p != 0)

theorem no_residue {p a b c d e f j : ℕ} (hp : 0 < p) (h : blocked p a b c d e f = true) :
    ¬ ((((((a:ℤ)*j+b)*j+c)*j+d)*j+e)*j+f) ≡ 0 [ZMOD p] := by
  intro he
  have hr := List.all_eq_true.mp h (j%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  have ht := Int.natCast_modEq_iff.mpr (Nat.mod_modEq j p)
  have hh : ((((((a:ℤ)*↑(j%p)+b)*↑(j%p)+c)*↑(j%p)+d)*↑(j%p)+e)*↑(j%p)+f) ≡
      ((((((a:ℤ)*j+b)*j+c)*j+d)*j+e)*j+f) [ZMOD p] := by gcongr
  have hv := hh.trans he
  have hn : (((((a*(j%p)+b)*(j%p)+c)*(j%p)+d)*(j%p)+e)*(j%p)+f) ≡ 0 [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact hv
  unfold Nat.ModEq at hn
  rw [Nat.zero_mod] at hn
  simp [hn] at hr

end Erdos699I3.Quintic
