module

public import Erdos699.CubicOdd

/-!
# An integral equation for the sixfold cover in the cubic case

This is the arithmetic input to the spectral estimate in CubicCover.md. No
analytic result or assumption is used here. The equation is the one in the
first triple of zpx320's effective finiteness paper. Writing G = gcd(n,j),
N = n/G, J = j/G, K = (n-j)/G, M = (n-2)/2, X = 3JK/(n-1), we use

  C = X² (G²X-3) / M²,    q = X (K-J) / M,    4X³ = C N² + 3q².

The integrality follows from divisibilities by entire products of neighbors.
In particular this argument requires no partition of prime powers into labels.
-/

@[expose] public section

namespace Erdos699I3
namespace Cover

private lemma support {n j G N : ℕ} (hn : 0 < n) (hN : n = G * N)
    (hG : G = n.gcd j) (hc : cpart n ∣ j) : N ∣ 3 * 2 ^ n.factorization 2 := by
  obtain ⟨D, hd⟩ : cpart n ∣ G := hG.symm ▸ Nat.dvd_gcd (cpart_dvd n) hc
  have hcp : 0 < cpart n := Nat.pos_of_ne_zero (cpart_ne_zero hn.ne')
  have he : N * D = 2 ^ n.factorization 2 * 3 ^ e3 n := by
    apply Nat.eq_of_mul_eq_mul_left hcp
    calc
      _ = G * N := by rw [hd]; ring
      _ = n := hN.symm
      _ = _ := by rw [mul_comm (cpart n), decomp]
  have hv : 3 ^ e3 n ∣ 3 := by
    rcases e3_cases n with h | h <;> simp [h]
  rw [mul_comm]
  exact (show N ∣ 2 ^ n.factorization 2 * 3 ^ e3 n from ⟨D, he.symm⟩).trans
    (Nat.mul_dvd_mul_left _ hv)

private lemma quotient {n j c G J K M : ℕ}
    (hj : 3 < j) (hc : j < c) (hn : n = j + c) (h4 : 4 ∣ n)
    (hM : 2 * M + 2 = n) (hj' : j = G * J) (hc' : c = G * K)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) :
    ∃ X : ℕ, 3 * (J * K) = (n - 1) * X ∧ 6 < G ^ 2 * X ∧ G ^ 2 * X ≤ 2 * M := by
  have hnG : G ∣ n := by rw [hn, hj', hc', ← mul_add]; exact Nat.dvd_mul_right _ _
  have hCG : (n - 1).Coprime G := by
    apply Nat.Coprime.of_dvd_right hnG
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ n) |>.mpr (Nat.coprime_one_right _)).symm
  have hsc : n - 1 ∣ 3 * (j * c) := by
    apply (Nat.dvd_add_left h1).mp
    rw [show 3 * (j * c) + 3 * (j * (j - 1)) = (n - 1) * (3 * j) by
      zify [show 1 ≤ j by omega, show 1 ≤ n by omega]
      rw [hn]; push_cast; ring]
    exact Nat.dvd_mul_right _ _
  have hs : n - 1 ∣ 3 * (J * K) := by
    apply (hCG.pow_right 2).dvd_of_dvd_mul_left
    rwa [show G ^ 2 * (3 * (J * K)) = 3 * (j * c) by rw [hj', hc']; ring]
  obtain ⟨X, hx⟩ := hs
  have hz : (n - 1) * (G ^ 2 * X) = 3 * (j * c) := by rw [hj', hc']; linear_combination G^2 * hx.symm
  refine ⟨X, hx, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := n - 1)
    rw [hz]
    zify [show 1 ≤ n by omega]
    nlinarith only [show (n : ℤ) = j + c by omega,
      mul_nonneg (show 0 ≤ (j : ℤ) - 4 by omega) (show 0 ≤ (c : ℤ) - 5 by omega),
      show 4 ≤ (j : ℤ) by omega, show 5 ≤ (c : ℤ) by omega]
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n - 1)
    rw [hz, show 2 * M = n - 2 by omega]
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
    nlinarith only [sq_nonneg ((j : ℤ) - c), congrArg (fun a : ℤ => a ^ 2)
      (show (n : ℤ) = j + c by omega),
      mul_nonneg (show 0 ≤ (n : ℤ) by omega) (show 0 ≤ (n : ℤ) - 12 by omega)]

private lemma divisibilities {n j c G J K M X P : ℕ}
    (hj : 3 < j) (hc : j < c) (hn : n = j + c) (h4 : 4 ∣ n)
    (hM : 2 * M + 2 = n) (hj' : j = G * J) (hc' : c = G * K)
    (hx : 3 * (J * K) = (n - 1) * X) (hp : P + 3 = G ^ 2 * X)
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2)) :
    M ^ 2 ∣ X ^ 2 * P ∧ M ∣ X * (K - J) := by
  have hnG : G ∣ n := by rw [hn, hj', hc', ← mul_add]; exact Nat.dvd_mul_right _ _
  have hcm : M.Coprime G := by
    apply Nat.Coprime.of_dvd_right hnG
    rw [← hM, Nat.coprime_mul_right_add_right]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hcs : M.Coprime (n - 1) := by
    rw [show n - 1 = 2 * M + 1 by omega, Nat.coprime_mul_right_add_right]
    exact Nat.coprime_one_right _
  have ht : M ∣ j * (j - 1) * (j - 2) := by
    exact ((show M ∣ n - 2 from ⟨2, by omega⟩).mul_left (n - 1)).trans h2
  have ha : M ∣ j * c * (j - 1) := by
    apply (Nat.dvd_add_left ht).mp
    rw [show j * c * (j - 1) + j * (j - 1) * (j - 2) = (n - 2) * (j * (j - 1)) by
      zify [show 1 ≤ j by omega, show 2 ≤ j by omega, show 2 ≤ n by omega]
      rw [hn]; push_cast; ring]
    exact (show M ∣ n - 2 from ⟨2, by omega⟩).mul_right _
  have hb : M ∣ j * c * (c - 1) := by
    apply (Nat.dvd_add_left ha).mp
    rw [← mul_add, show c - 1 + (j - 1) = n - 2 by omega]
    exact (show M ∣ n - 2 from ⟨2, by omega⟩).mul_left _
  have hz : 3 * (j * c) = (n - 1) * (G ^ 2 * X) := by
    rw [hj', hc']; linear_combination G ^ 2 * hx
  have hdiv (a : ℕ) (ha' : M ∣ j * c * a) : M ∣ X * a := by
    apply ((hcm.pow_right 2).mul_right hcs).dvd_of_dvd_mul_left
    rw [show G ^ 2 * (n - 1) * (X * a) = 3 * (j * c * a) by linear_combination a * hz.symm]
    exact ha'.mul_left _
  have hpa := hdiv _ ha
  have hpb := hdiv _ hb
  have hp' : (n - 1) * P = 3 * ((j - 1) * (c - 1)) := by
    have hz' : 3 * (j * c) = (n - 1) * (P + 3) := by rw [hp, hz]
    zify [show 1 ≤ n by omega, show 1 ≤ j by omega, show 1 ≤ c by omega] at hz' ⊢
    have hnc : (n : ℤ) = j + c := by omega
    linear_combination -hz' - 3 * hnc
  constructor
  · apply (hcs.pow_left 2).dvd_of_dvd_mul_left
    rw [show (n - 1) * (X ^ 2 * P) = X ^ 2 * ((n - 1) * P) by ring, hp',
        show X ^ 2 * (3 * ((j - 1) * (c - 1))) = 3 * (X * (j - 1) * (X * (c - 1))) by ring]
    simpa only [pow_two] using (Nat.mul_dvd_mul hpa hpb).mul_left 3
  · apply hcm.dvd_of_dvd_mul_left
    have hd := Nat.dvd_sub hpb hpa
    rwa [← Nat.mul_sub, show c - 1 - (j - 1) = c - j by omega, hc', hj', ← Nat.mul_sub,
      mul_left_comm] at hd

private lemma equation {n G J K M N X C P q : ℕ}
    (hn : n = G * N) (hM : 2 * M + 2 = n) (hN : N = J + K)
    (hjk : J < K) (hx : 3 * (J * K) = (n - 1) * X) (hp : P + 3 = G ^ 2 * X)
    (hC : X ^ 2 * P = M ^ 2 * C) (hq : X * (K - J) = M * q)
    (hM0 : 0 < M) : 4 * X ^ 3 = C * N ^ 2 + 3 * q ^ 2 := by
  have hn2 : 4 * M ^ 2 + 4 * (n - 1) = G ^ 2 * N ^ 2 := by
    rw [← mul_pow, ← hn, ← hM, show 2 * M + 2 - 1 = 2 * M + 1 by omega]
    ring
  have hD : N ^ 2 = (K - J) ^ 2 + 4 * (J * K) := by
    rw [hN]; zify [hjk.le]; ring
  have he : 4 * M ^ 2 * X = P * N ^ 2 + 3 * (K - J) ^ 2 := by
    linear_combination X * hn2 - N ^ 2 * hp + 3 * hD + 4 * hx
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hM0 2)
  calc
    _ = X ^ 2 * (4 * M ^ 2 * X) := by ring
    _ = M ^ 2 * C * N ^ 2 + 3 * (M * q) ^ 2 := by rw [he, ← hC, ← hq]; ring
    _ = _ := by ring

private lemma size {n G M N X C P : ℕ}
    (hn : n = G * N) (hM : 2 * M + 2 = n) (hM0 : 0 < M)
    (hp : P + 3 = G ^ 2 * X) (hz : 6 < G ^ 2 * X) (hu : G ^ 2 * X ≤ 2 * M)
    (hC : X ^ 2 * P = M ^ 2 * C) :
    0 < C ∧ C * G ^ 4 < 4 * n ∧ 2 * X ^ 3 < C * N ^ 2 := by
  have hX : 0 < X := Nat.pos_of_mul_pos_left (by omega : 0 < G ^ 2 * X)
  have hP : 0 < P := by omega
  have hc : 0 < C := Nat.pos_of_mul_pos_left (by rw [← hC]; positivity : 0 < M ^ 2 * C)
  refine ⟨hc, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := M ^ 2)
    have ht := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hu 2)
      (by omega : P < 2 * M) (pow_pos (by omega : 0 < 2 * M) 2)
    calc
      _ = (G ^ 2 * X) ^ 2 * P := by rw [← mul_assoc, ← hC]; ring
      _ < (2 * M) ^ 2 * (2 * M) := ht
      _ < _ := by rw [← hM]; nlinarith only [pow_pos hM0 2]
  · apply Nat.lt_of_mul_lt_mul_left (a := M ^ 2)
    have h1 := Nat.pow_lt_pow_left (show 2 * M < n by omega) (by decide : 2 ≠ 0)
    have h2 : n ^ 2 * X ≤ 2 * P * N ^ 2 := by
      rw [hn, mul_pow, show G ^ 2 * N ^ 2 * X = (G ^ 2 * X) * N ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 := Nat.mul_lt_mul_of_pos_right h1 hX
    have h4 := Nat.mul_lt_mul_of_pos_right (h3.trans_le h2) (pow_pos hX 2)
    rw [← mul_assoc (M ^ 2) C, ← hC]
    linarith only [h4]

private lemma parity {n j G N J K X a : ℕ}
    (hn : n = G * N) (hj : j = G * J) (hG : G = n.gcd j)
    (hG0 : 0 < G) (hn0 : 12 ≤ n) (hN : N = J + K)
    (hs : N ∣ 3 * 2 ^ a) (hu : G ^ 4 < 4 * n)
    (hx : 3 * (J * K) = (n - 1) * X) : 2 ∣ N ∧ Odd X := by
  have hNe : 2 ∣ N := by
    by_contra ho
    have hco := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show N % 2 = 1 by omega))
    have hs' := (hco.pow_right a).dvd_of_dvd_mul_right hs
    have h3 := Nat.le_of_dvd (by decide : 0 < 3) hs'
    have hg4 : 4 ≤ G := by
      have := Nat.mul_le_mul_left G h3
      omega
    have hc := Nat.pow_le_pow_left hg4 3
    have hd := Nat.mul_le_mul_right G hc
    have he := Nat.mul_le_mul_left G h3
    nlinarith only [hd, he, hn, hu, hG0]
  have hj' : ¬ 2 ∣ J := by
    intro h
    have hd : G * 2 ∣ G := by
      rw [hG]
      apply Nat.dvd_gcd
      · rw [← hG, hn]; exact Nat.mul_dvd_mul_left G hNe
      · rw [← hG, hj]; exact Nat.mul_dvd_mul_left G h
    exact (show ¬ G * 2 ≤ G by omega) (Nat.le_of_dvd hG0 hd)
  have hk' : ¬ 2 ∣ K := by omega
  have hx' : ¬ 2 ∣ X := by
    intro h
    have hd : 2 ∣ 3 * (J * K) := by rw [hx]; exact h.mul_left _
    rcases Nat.prime_two.dvd_mul.mp hd with h3 | h'
    · omega
    exact (Nat.prime_two.dvd_mul.mp h').elim hj' hk'
  exact ⟨hNe, Nat.odd_iff.mpr (by omega)⟩


/-- The variables needed for counting. The identity `mono` retains the
information used to recover G uniquely after X and q are known. -/
structure Data (G N X C q : ℕ) : Prop where
  gpos : 0 < G
  npos : 0 < N
  xpos : 0 < X
  cpos : 0 < C
  qpos : 0 < q
  size : C * G ^ 3 < 4 * N
  lower : 2 * X ^ 3 < C * N ^ 2
  eqn : 4 * X ^ 3 = C * N ^ 2 + 3 * q ^ 2
  error : q * G < 3 * X
  mono : 3 * q ^ 2 * G ^ 2 + 4 * C * N * G = 4 * C + 12 * X ^ 2

private lemma data_of_aux {n G J K M N X C P q : ℕ}
    (hn : n = G * N) (hM : 2 * M + 2 = n) (hN : N = J + K)
    (hn0 : 12 ≤ n) (hp : P + 3 = G ^ 2 * X)
    (hC : X ^ 2 * P = M ^ 2 * C) (hq : X * (K - J) = M * q)
    (hC0 : 0 < C) (hCG : C * G ^ 4 < 4 * n)
    (hXC : 2 * X ^ 3 < C * N ^ 2) (hq0 : 0 < q)
    (he : 4 * X ^ 3 = C * N ^ 2 + 3 * q ^ 2) :
    Data G N X C q := by
  have hx : 0 < X := Nat.pos_of_mul_pos_left (by omega : 0 < G ^ 2 * X)
  have hg : 0 < G := Nat.pos_of_mul_pos_right (by omega : 0 < G * N)
  have hnp : 0 < N := Nat.pos_of_mul_pos_left (by omega : 0 < G * N)
  refine ⟨hg, hnp, hx, hC0, hq0, ?_, hXC, he, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := G)
    rw [mul_assoc, ← pow_succ, mul_assoc, mul_comm N, ← hn]
    exact hCG
  · apply Nat.lt_of_mul_lt_mul_left (a := M)
    have hl : (K - J) * G < 3 * M := by
      have hh := Nat.mul_le_mul_right G (show K - J ≤ N by omega)
      rw [mul_comm N] at hh
      omega
    calc
      _ = X * ((K - J) * G) := by rw [← mul_assoc, ← hq, mul_assoc]
      _ < X * (3 * M) := Nat.mul_lt_mul_of_pos_left hl hx
      _ = _ := by ring
  · have hs : 4 * M ^ 2 + 4 * G * N = G ^ 2 * N ^ 2 + 4 := by
      rw [← mul_pow, ← hn, mul_assoc, ← hn, ← hM]
      ring
    linear_combination 4 * X ^ 2 * hp.symm + 4 * hC + C * hs - G ^ 2 * he

/-- If G is large, this equation has a small nonnegative remainder. -/
theorem Data.remainder {G N X C q A : ℕ} (d : Data G N X C q) (hg : A ^ 7 ≤ G) :
    A ^ 14 * (4 * X ^ 3 - C * N ^ 2) ≤ 27 * X ^ 2 := by
  have h := Nat.pow_le_pow_left ((Nat.mul_le_mul_left q hg).trans d.error.le) 2
  rw [d.eqn, Nat.add_sub_cancel_left]
  linarith only [h]

private lemma no_next {G N X Y C q r : ℕ} (hg : 3 ≤ G) (d : Data G N Y C r)
    (hq : 4 * X ^ 3 = C * N ^ 2 + 3 * q ^ 2) (hlt : X < Y) : False := by
  have he : r < Y := by
    have := Nat.mul_le_mul_left r hg
    have := d.error
    omega
  have hu : 4 * Y ^ 2 ≤ 4 * Y ^ 3 - 4 * X ^ 3 := by
    have hh := Nat.mul_le_mul_right (Y ^ 2) (show X + 1 ≤ Y from hlt)
    have h2 := Nat.mul_le_mul_left X (Nat.pow_le_pow_left hlt.le 2)
    have h3 : 4 * Y ^ 2 + 4 * X ^ 3 ≤ 4 * Y ^ 3 := by linarith only [hh, h2]
    omega
  have ht := Nat.pow_le_pow_left he.le 2
  have heq := d.eqn
  have hY0 := pow_pos d.xpos 2
  omega

/-- For a fixed smooth factor N and code C, at most one value of G ≥ 3 occurs. -/
theorem unique {G H N X Y C q r : ℕ} (hg : 3 ≤ G) (hh : 3 ≤ H)
    (d : Data G N X C q) (e : Data H N Y C r) : G = H := by
  have hxy : X = Y := le_antisymm
    (le_of_not_gt (no_next hg d e.eqn)) (le_of_not_gt (no_next hh e d.eqn))
  subst Y
  have hq : q ^ 2 = r ^ 2 := by have := d.eqn; have := e.eqn; omega
  have ht := d.mono
  have hu := e.mono
  rw [← hq] at hu
  have hp := d.cpos
  have hn := d.npos
  have hinc : StrictMono (fun z : ℕ => 3 * q ^ 2 * z ^ 2 + 4 * C * N * z) := by
    intro a b hab
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le 2))
      (Nat.mul_lt_mul_of_pos_left hab (by positivity))
  exact hinc.injective (ht.trans hu.symm)

end Cover

/-- The cover data together with its original coordinates. These keep
the congruence information needed for the associated binary cubic. -/
theorem i3_cover_coordinates {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ G N J K X C q : ℕ, G = n.gcd j ∧ n = G * N ∧ j = G * J ∧ N = J + K ∧ J < K ∧
      N ∣ 3 * 2 ^ n.factorization 2 ∧ 2 ∣ N ∧ Odd X ∧
      3 * (J * K) = (n - 1) * X ∧ G ^ 2 * X < n ∧
      X * (K - J) = (n - 2) / 2 * q ∧ Cover.Data G N X C q := by
  obtain ⟨h4, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have hn0 : 12 ≤ n := by omega
  let G := n.gcd j
  have hG : G = n.gcd j := rfl
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_left j (by omega)
  obtain ⟨J, hj'⟩ := (show G ∣ j from Nat.gcd_dvd_right n j)
  obtain ⟨K, hc'⟩ := (show G ∣ n - j from Nat.dvd_sub (Nat.gcd_dvd_left n j)
    (Nat.gcd_dvd_right n j))
  have hjk : J < K := Nat.lt_of_mul_lt_mul_left (a := G) (by omega)
  have hn : n = G * (J + K) := by rw [mul_add]; omega
  let M := (n - 2) / 2
  have hM : 2 * M + 2 = n := by unfold M; omega
  have hM0 : 0 < M := by omega
  have hc : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hs := Cover.support (by omega) hn hG hc
  obtain ⟨X, hx, hz, hu⟩ := Cover.quotient (c := n - j) hj (by omega) (by omega)
    h4 hM hj' hc' h1
  let P := G ^ 2 * X - 3
  have hp : P + 3 = G ^ 2 * X := by unfold P; omega
  obtain ⟨⟨C, hC⟩, ⟨q, hq⟩⟩ := Cover.divisibilities (c := n - j) hj (by omega)
    (by omega) h4 hM hj' hc' hx hp h2
  obtain ⟨hC0, hCG, hXC⟩ := Cover.size hn hM hM0 hp hz hu hC
  have hg4 : G ^ 4 < 4 * n :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (G ^ 4) hC0) hCG
  obtain ⟨he, ho⟩ := Cover.parity hn hj' hG hG0 hn0 rfl hs hg4 hx
  have hq0 : 0 < q := by
    have hX : 0 < X := Nat.pos_of_mul_pos_left (by omega : 0 < G ^ 2 * X)
    exact Nat.pos_of_mul_pos_left (by rw [← hq]; exact Nat.mul_pos hX (Nat.sub_pos_of_lt hjk)
      : 0 < M * q)
  have heq := Cover.equation hn hM rfl hjk hx hp hC hq hM0
  exact ⟨G, J + K, J, K, X, C, q, hG, hn, hj', rfl, hjk, hs, he, ho, hx, by omega, hq,
    Cover.data_of_aux hn hM rfl hn0 hp hC hq hC0 hCG hXC hq0 heq⟩

/-- A bad cubic pair gives an integer solution to this constrained Mordell
equation. Here the odd part of N divides 3. -/
theorem i3_cover_profile {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N X C q : ℕ, n = n.gcd j * N ∧ N ∣ 3 * 2 ^ n.factorization 2 ∧
      2 ∣ N ∧ Odd X ∧ Cover.Data (n.gcd j) N X C q := by
  obtain ⟨G, N, J, K, X, C, q, rfl, hn, -, -, -, hs, he, ho, -, -, -, hdata⟩ :=
    i3_cover_coordinates hj hjn hg
  exact ⟨N, X, C, q, hn, hs, he, ho, hdata⟩

/-- A bad cubic pair gives an integer solution to this constrained Mordell
equation. Here the odd part of N divides 3. -/
theorem i3_cover_equation {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N X C q : ℕ, n = n.gcd j * N ∧ N ∣ 3 * 2 ^ n.factorization 2 ∧
      2 ∣ N ∧ Odd X ∧ 0 < C ∧ C * (n.gcd j) ^ 4 < 4 * n ∧
      0 < q ∧ 2 * X ^ 3 < C * N ^ 2 ∧ 4 * X ^ 3 = C * N ^ 2 + 3 * q ^ 2 := by
  obtain ⟨N, X, C, q, hn, hs, he, ho, d⟩ := i3_cover_profile hj hjn hg
  refine ⟨N, X, C, q, hn, hs, he, ho, d.cpos, ?_, d.qpos, d.lower, d.eqn⟩
  have h := Nat.mul_lt_mul_of_pos_right d.size d.gpos
  rwa [mul_assoc, ← pow_succ, mul_assoc, mul_comm N, ← hn] at h

/-- Elementary elimination of C and N. This standalone implication makes
the numerical consequence of the proposed spectral estimate explicit. -/
theorem i3_cover_elimination {n G N C : ℕ} (hn : n = G * N) (hn0 : 0 < n)
    (hC : C * G ^ 4 < 4 * n) (hb : N ^ 2 < 2 ^ 238 * C ^ 25) :
    G ^ 98 < 2 ^ 288 * n ^ 23 := by
  have hg0 : 0 < G := Nat.pos_of_mul_pos_right (by rw [← hn]; exact hn0 : 0 < G * N)
  have h1 := Nat.mul_lt_mul_of_pos_left hb (pow_pos hg0 100)
  have h2 := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left hC (by decide : 25 ≠ 0)) (by positivity : 0 < 2 ^ 238)
  apply Nat.lt_of_mul_lt_mul_right (a := n ^ 2)
  calc
    _ = G ^ 100 * N ^ 2 := by rw [hn]; ring
    _ < G ^ 100 * (2 ^ 238 * C ^ 25) := h1
    _ = 2 ^ 238 * (C * G ^ 4) ^ 25 := by ring
    _ < 2 ^ 238 * (4 * n) ^ 25 := h2
    _ = _ := by rw [show 288 = 238 + 50 by decide, pow_add]; ring

end Erdos699I3
