module

public import Erdos699.CubicHessianFloor
public import Erdos699.CubicOrderBoundary
public import Erdos699.CubicFrontier

/-!
# A large power dividing both binomial coefficients and the row

The row-shape formulation is motivated by A. Shaik's index-three reduction
(arshad3e/erdos-699-index-3). Here the bad-pair hypothesis yields a bound on
the same power in all three integers. The normalized discriminant bounds its
fourth power, and the shifted quotients control its size relative to the
two-part of the column. No search output is used.
-/

@[expose] public section
namespace Erdos699I3

private theorem row_choose {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    n ∣ n.choose j * j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact ⟨m.choose k,(Nat.add_one_mul_choose_eq m k).symm⟩

private theorem common_power {n j a d : ℕ} (hn : 0 < n) (hj : 0 < j)
    (hr : n=n.gcd j*d*2^a) :
    2^a ∣ n ∧ 2^a ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  have hpow : 2^a ∣ n := hr.symm ▸ dvd_mul_left _ _
  refine ⟨hpow,Nat.dvd_gcd ?_ ?_⟩
  · exact ((show Nat.Coprime 2 3 by decide).pow_left a).dvd_of_dvd_mul_right
      (hpow.trans (row_choose hn (by decide : 0 < 3)))
  have hgd := Nat.gcd_dvd_left n j
  have hg := Nat.gcd_pos_of_pos_left j hn
  have hd : 2^a ∣ n / n.gcd j := by
    apply (Nat.dvd_div_iff_mul_dvd hgd).mpr
    exact ⟨d,hr.trans (by ring)⟩
  apply hd.trans
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' hgd,mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right n j)]
  exact row_choose hn hj

private theorem common_size {n H a : ℕ} (hr : n=H*2^a)
    (hl : 24144*H^4 < 27*n) : 24144*n^3 < 27*(2^a)^4 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  calc
    n*(24144*n^3) = 24144*H^4*(2^a)^4 := by rw [hr]; ring
    _ < 27*n*(2^a)^4 := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by ring

private theorem column_size {n j a d t : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hd : d=1 ∨ d=3) (hr : n=n.gcd j*d*2^a) (ht : 2^t ∣ j) :
    80*(2^t)^3*n^2 < 81*(2^a)^3 := by
  obtain ⟨m⟩ := Form.exists_model hj hjn hg
  have hc : j=n.gcd j*m.J := m.col.trans (by rw [m.gcd])
  have htG : 2^t ∣ n.gcd j :=
    ((Nat.coprime_two_left.mpr m.odd).pow_left t).dvd_of_dvd_mul_right (hc ▸ ht)
  have hG := Nat.gcd_pos_of_pos_left j (show 0 < n by omega)
  obtain ⟨s,v,hv,hg'⟩ := Nat.exists_eq_two_pow_mul_odd hG.ne'
  have hts : 2^t ≤ 2^s := Nat.le_of_dvd (by positivity)
    (((Nat.coprime_two_left.mpr hv).pow_left t).dvd_of_dvd_mul_right (hg' ▸ htG))
  have hs : 2^s ∣ j := (show 2^s ∣ n.gcd j from ⟨v,hg'⟩).trans (Nat.gcd_dvd_right n j)
  have hu : v*d ∣ n := ⟨2^s*2^a,by rw [hr,hg']; ring⟩
  have ho : Odd (v*d) := hv.mul (by rcases hd with rfl|rfl <;> decide)
  have hb := (i3_column_boundary hj hjn hg hs).2.2.2 (v*d) hu ho
  apply lt_of_le_of_lt (Nat.mul_le_mul_right (n^2)
    (Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hts 3)))
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  calc
    n*(80*(2^s)^3*n^2) = 80*(2^s)^6*(v*d)^3*(2^a)^3 := by rw [hr,hg']; ring
    _ < 81*n*(2^a)^3 := Nat.mul_lt_mul_of_pos_right hb.1 (by positivity)
    _ = _ := by ring

/-- One and the same power divides n and both binomial coefficients.
The last bound is simultaneous over all powers of two dividing j. -/
theorem i3_common_power {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a : ℕ, 53 ≤ a ∧ 2^a ∣ n ∧ 2^a ∣ Nat.gcd (n.choose 3) (n.choose j) ∧
      24144*n^3 < 27*(2^a)^4 ∧
      ∀ t : ℕ, 2^t ∣ j → 80*(2^t)^3*n^2 < 81*(2^a)^3 ∧
        t+45 ≤ a ∧ 2^(t+53) ∣ n ∧ 2^(2*t+45) ∣ n := by
  obtain ⟨a,d,e,f,hd,hr,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hl,-⟩ := i3_hessian_floor hj hjn hg
  have hn := (i3_frontier hj hjn hg).2
  have hb := common_size hr hl
  obtain ⟨hpow,hdiv⟩ := common_power (by omega) (by omega) hr
  have ha : 53 ≤ a := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 52 by omega)) 4
    have := Nat.pow_le_pow_left hn.le 3
    omega
  refine ⟨a,ha,hpow,hdiv,hb,?_⟩
  intro t ht
  have hc := column_size hj hjn hg hd hr ht
  have hta : t+45 ≤ a := by
    by_contra! h
    have hp := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ t+44 by omega)) 3
    rw [pow_add,mul_pow] at hp
    have hn' := Nat.mul_le_mul_left ((2^t)^3) (Nat.pow_le_pow_left hn.le 2)
    have ht' : 0 < (2^t)^3 := by positivity
    linarith only [ht',hn',hc,hp]
  have htg := Nat.dvd_gcd ((Nat.pow_dvd_pow 2 (show t ≤ a by omega)).trans hpow) ht
  have rows (s : ℕ) (hs : s ≤ a) : 2^(t+s) ∣ n := by
    rw [pow_add,hr]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left htg _) (Nat.pow_dvd_pow 2 hs)
  exact ⟨hc,hta,rows 53 ha,by rw [show 2*t+45=t+(t+45) by omega]; exact rows _ hta⟩

/-- A direct test for the original prime threshold, without auxiliary variables. -/
theorem i3_gcd_test {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (h : 27*(Nat.gcd (n.choose 3) (n.choose j))^4 ≤ 24144*n^3 ∨
      ¬ 2^53 ∣ Nat.gcd (n.choose 3) (n.choose j) ∨
      ∃ t : ℕ, 2^t ∣ j ∧ (¬2^(t+53) ∣ n ∨ ¬2^(2*t+45) ∣ n ∨
        ¬2^(t+45) ∣ Nat.gcd (n.choose 3) (n.choose j))) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  obtain ⟨a,ha,-,hg,hb,hs⟩ := i3_common_power hj (by omega : 2*j ≤ n) (by
    intro p hp hdiv
    have := hp.two_le
    by_contra hn
    exact hbad ⟨p,hp,by omega,hdiv⟩)
  rcases h with h | h | ⟨t,ht,h⟩
  · have hp := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.choose_pos (by omega : 3 ≤ n))
    exact hb.not_ge ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (Nat.le_of_dvd hp hg) 4)).trans h)
  · exact h ((Nat.pow_dvd_pow 2 ha).trans hg)
  obtain ⟨-,hta,h₁,h₂⟩ := hs t ht
  exact h.elim (· h₁) (fun h' => h'.elim (· h₂) (· ((Nat.pow_dvd_pow 2 hta).trans hg)))

end Erdos699I3
