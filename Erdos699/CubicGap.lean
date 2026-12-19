module

public import Erdos699.CubicCover

/-!
# A scaled gap between consecutive cubes

Put N = n / gcd(n,j), G = gcd(n,j). In the integral cover the real
cube root of C*N²/4 lies in the open interval (X - 1/G², X).
This gives an integer test for every scale, including G = 1, and
determines both the row and the column from just (N,C).
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

variable {G H N X Y C q r : ℕ}

theorem Data.short (d : Data G N X C q) (hn : 2 ≤ N) : q * G < 2 * X := by
  have hp := d.gpos
  have hn' : 1 < N * G := by nlinarith
  have hh := Nat.mul_lt_mul_of_pos_left hn' d.cpos
  have hm := d.mono
  rw [mul_assoc (4 * C), mul_assoc 4 C] at hm
  by_contra! h
  have h' := Nat.pow_le_pow_left h 2
  nlinarith only [hm, hh, h']

private lemma gap_aux {w x a b : ℕ} (hw : 0 < w) (hx : 0 < x)
    (ha : a < 2*x) (hb : b+1 = w*x) :
    3*w^2*a^2 + 4*b^3 < 4*(w*x)^3 := by
  have h0 : a^2 + 4*x ≤ 4*x^2 + 1 := by
    have hh := Nat.pow_le_pow_left (show a ≤ 2*x-1 by omega) 2
    zify [show 1 ≤ 2*x by omega] at hh ⊢
    nlinarith only [hh]
  have h1 := Nat.mul_le_mul_left (3*w^2) h0
  have h2 : 12*w*x + 3*w^2 < 12*w^2*x + 4 := by
    have h3 : 0 ≤ w*(w-1)*(x-1) := Nat.zero_le _
    zify [show 1 ≤ w by omega, show 1 ≤ x by omega] at h3 ⊢
    nlinarith only [h3, sq_nonneg ((w : ℤ)-1), show (1:ℤ) ≤ w by omega]
  have hid : 4*b^3 + 12*(w*x)^2 + 4 = 4*(w*x)^3 + 12*(w*x) := by
    rw [← hb]
    ring
  nlinarith only [hid, h1, h2]

/-- The scaled interval contains no smaller integer cube. -/
theorem Data.scaled_gap (d : Data G N X C q) (hn : 2 ≤ N)
    {w : ℕ} (hw : 0 < w) (hs : w ≤ G^2) :
    4*(w*X-1)^3 < w^3*C*N^2 ∧ w^3*C*N^2 < 4*(w*X)^3 := by
  have hx := d.xpos
  have hq := d.qpos
  have hg := gap_aux hw hx (d.short hn)
    (show w*X-1+1 = w*X by have := Nat.mul_pos hw hx; omega)
  have hle := Nat.mul_le_mul_left (3*w^2*q^2) hs
  have h := congrArg (w^3 * ·) d.eqn
  have hpos : 0 < w^3*q^2 := by positivity
  constructor
  · nlinarith only [hg, hle, h]
  · nlinarith only [h, hpos]

theorem Data.non_cube (d : Data G N X C q) (hn : 2 ≤ N) (heven : 2 ∣ N) (a w : ℕ)
    (hw : 0 < w) : w^3*C*N^2 ≠ 4*a^3 := by
  intro h
  have hp := d.gpos
  obtain ⟨hl,hu⟩ := d.scaled_gap hn (by decide : 0 < 1) (show 1 ≤ G^2 from pow_pos hp 2)
  simp only [one_pow, one_mul] at hl hu
  have hdiv : w ∣ a := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    have h0 : 4 ∣ C*N^2 := by
      exact dvd_mul_of_dvd_right (show 2^2 ∣ N^2 from pow_dvd_pow_of_dvd heven 2) C
    obtain ⟨b,hb⟩ := h0
    rw [mul_assoc, hb] at h
    exact ⟨b, by nlinarith only [h]⟩
  obtain ⟨b,rfl⟩ := hdiv
  have he : C*N^2 = 4*b^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hw 3)
    linear_combination h
  rw [he] at hl hu
  rcases lt_or_ge b X with hh | hh
  · have := Nat.pow_le_pow_left (show b ≤ X-1 by omega) 3
    omega
  · have := Nat.pow_le_pow_left hh 3
    omega

/-- No large-gcd hypothesis is needed to recover the row. -/
theorem Data.determined (d : Data G N X C q) (e : Data H N Y C r) (hn : 2 ≤ N) :
    X = Y ∧ q = r ∧ G = H := by
  obtain ⟨hd,hd'⟩ := d.scaled_gap hn (by decide : 0 < 1) (show 1 ≤ G^2 from pow_pos d.gpos 2)
  obtain ⟨he,he'⟩ := e.scaled_gap hn (by decide : 0 < 1) (show 1 ≤ H^2 from pow_pos e.gpos 2)
  simp only [one_pow, one_mul] at hd hd' he he'
  have hxy : X = Y := by
    rcases lt_trichotomy X Y with h|h|h
    · have := Nat.pow_le_pow_left (show X ≤ Y-1 by omega) 3
      omega
    · exact h
    · have := Nat.pow_le_pow_left (show Y ≤ X-1 by omega) 3
      omega
  subst Y
  have hq : q^2 = r^2 := by have := d.eqn; have := e.eqn; omega
  have hqr : q = r := (Nat.pow_left_injective (by decide : 2 ≠ 0)) hq
  subst r
  refine ⟨rfl,rfl,?_⟩
  have hp := d.cpos
  have hinc : StrictMono (fun z : ℕ => 3*q^2*z^2 + 4*C*N*z) := by
    intro a b hab
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le 2))
      (Nat.mul_lt_mul_of_pos_left hab (by positivity))
  exact hinc.injective (d.mono.trans e.mono.symm)

/-- Both coordinates of a pair are recoverable from the two positive
parameters N and C, even if the row gcd is 1 or 2. -/
def Code (n j N C : ℕ) : Prop :=
  2 ∣ N ∧ 2*j ≤ n ∧ ∃ G X q : ℕ, n = G*N ∧ Data G N X C q ∧
    X*(n-2*j) = G*((n-2)/2)*q

theorem Code.injective {n j n' j' : ℕ} (h : Code n j N C) (h' : Code n' j' N C) :
    n = n' ∧ j = j' := by
  obtain ⟨he,hj,G,X,q,hn,d,ha⟩ := h
  obtain ⟨-,hj',H,Y,r,hn',e,hb⟩ := h'
  obtain ⟨rfl,rfl,rfl⟩ := d.determined e (Nat.le_of_dvd d.npos he)
  have hh := hn.trans hn'.symm
  rw [← hh] at hb hj'
  have heq := Nat.eq_of_mul_eq_mul_left d.xpos (ha.trans hb.symm)
  omega

end Cover

theorem i3_code {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N C, N ∣ 3*2^n.factorization 2 ∧ Cover.Code n j N C := by
  obtain ⟨G,N,J,K,X,C,q,-,hn,hj',hN,hjk,hs,he,-,-,-,hq,d⟩ :=
    i3_cover_coordinates hj hjn hg
  refine ⟨N,C,hs,he,hjn,G,X,q,hn,d,?_⟩
  have hd : n-2*j = G*(K-J) := by
    rw [hn,hj',hN,Nat.mul_sub, mul_add]
    omega
  rw [hd, mul_left_comm, hq, mul_assoc]

end Erdos699I3
