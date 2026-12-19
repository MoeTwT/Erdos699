module

public import Erdos699.RowSix

/-! A fixed slope and divisors of its nonzero constant, in each class modulo thirty. -/

@[expose] public section
namespace Erdos699.Row.Six

def rowOK (i e f g s a q : ℕ) (L : List Digit) (n : ℕ) : Bool :=
  let j := a*n/q
  if n%30 = s ∧ ¬2^(e+1) ∣ n ∧ ¬3^(f+1) ∣ n ∧ ¬5^(g+1) ∣ n ∧
      q*j = a*n ∧ 12*i < j ∧ j ≤ n/2
  then L.any (witness n i j)
  else true

def shifts : List ℕ :=
  [1,2,1,2,3,4,5,6,1,2,3,4,1,2,1,2,3,4,1,2,1,2,3,4,1,2,3,4,5,6]

def check (i e f g : ℕ) (L : List Digit) : Bool :=
  (List.range 30).all fun s =>
    let q := denom i e f g s
    let t := shifts[s]?.getD 0
    let r := (s+30-t)%30
    (List.range' 1 (q/2)).all fun a =>
      decide (t < i ∧ t ≤ 6 ∧ ¬2 ∣ r ∧ ¬3 ∣ r ∧ ¬5 ∣ r) &&
      paired (constant i a q t) t 30 r (r^3%30) (rowOK i e f g s a q L)

theorem sound {n i j e f g : ℕ} {L : List Digit} (hi : i = 6 ∨ i = 7)
    (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hc : check i e f g L = true) : 2^(e+1) ∣ n ∨ 3^(f+1) ∣ n ∨ 5^(g+1) ∣ n := by
  by_contra! h
  obtain ⟨he,hf,hg⟩ := h
  have hj' : 12*i < j := lt_of_not_ge (fun h' =>
    hbad (E699H1.twelve_mul n i j (by omega) hij hj h'))
  obtain ⟨a,ha,ha',heq⟩ := slope hi hij hj hbad he hf hg
  let s := n%30
  let q := denom i e f g s
  let t := shifts[s]?.getD 0
  let r := (s+30-t)%30
  have hq : 0 < q := denom_pos _ _ _ _ _
  simp only [check,List.all_eq_true,List.mem_range,List.mem_range'_1,Bool.and_eq_true,
    decide_eq_true_eq] at hc
  have hx := hc s (Nat.mod_lt _ (by decide)) a ⟨ha,by unfold s; omega⟩
  have ht : t < i ∧ t ≤ 6 ∧ ¬2 ∣ r ∧ ¬3 ∣ r ∧ ¬5 ∣ r := hx.1
  have hm : (n-t)%30 = r := by unfold r s; omega
  have hw : ¬2 ∣ n-t ∧ ¬3 ∣ n-t ∧ ¬5 ∣ n-t := by omega
  have hd := fixed hi hij hj hbad ht.1 hw heq
  have hr := paired_sound (by omega : t < n) hm hd hx.2
  have hdiv : a*n / denom i e f g s = j := by
    rw [← heq]
    exact Nat.mul_div_cancel_left _ hq
  have ht' : n%30 = s ∧ ¬2^(e+1) ∣ n ∧ ¬3^(f+1) ∣ n ∧ ¬5^(g+1) ∣ n ∧
      denom i e f g s*j = a*n ∧ 12*i < j ∧ j ≤ n/2 := ⟨rfl,he,hf,hg,heq,hj',hj⟩
  simp only [rowOK,hdiv,ite_eq_left ht',List.any_eq_true] at hr
  obtain ⟨⟨p,d,k⟩,_,hw⟩ := hr
  simp only [witness, decide_eq_true_eq] at hw
  obtain ⟨hp,hpi,hd',hk,hi',hj''⟩ := hw
  exact hbad ⟨p,hp,hpi,Nat.dvd_gcd
    (E699B3.dvd_choose_of_digit hp (by omega) hd' hi')
    (E699B3.dvd_choose_of_digit hp (by omega) hk hj'')⟩

end Erdos699.Row.Six
