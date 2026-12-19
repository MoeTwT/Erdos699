module

public import Erdos699.RowEight

/-! Checking the admissible slopes separately in each residue class. -/

@[expose] public section
namespace Erdos699.Row.Eight

def rowOK (s a q : ℕ) (L : List Digit) (n : ℕ) : Bool :=
  let j := a*n/q
  if n%210 = s ∧ clean n ∧ q*j = a*n ∧ 96 < j ∧ j ≤ n/2
  then L.any (witness n 8 j)
  else true

def shifts : List ℕ :=
  [1,2,1,2,3,4,5,6,7,0,0,0,1,2,1,2,3,4,1,2,1,2,3,4,1,2,3,4,5,6,
   1,2,1,2,3,4,5,6,1,2,3,4,1,2,1,2,3,4,1,2,3,4,5,6,1,2,3,4,5,6,
   1,2,1,2,3,4,5,6,1,2,3,4,1,2,1,2,3,4,5,6,1,2,3,4,1,2,3,4,5,6,
   1,2,3,4,5,6,7,0,1,2,3,4,1,2,1,2,3,4,1,2,1,2,3,4,1,2,3,4,5,6,
   7,0,1,2,3,4,5,6,1,2,3,4,1,2,3,4,5,6,1,2,1,2,3,4,1,2,3,4,5,6,
   1,2,1,2,3,4,5,6,1,2,3,4,5,6,1,2,3,4,1,2,1,2,3,4,1,2,3,4,5,6,
   1,2,1,2,3,4,5,6,1,2,3,4,1,2,1,2,3,4,1,2,1,2,3,4,5,6,7,0,0,0]

def mode (s b : ℕ) := if s = 10 then (if b = 1 then 4 else 1) else shifts[s]?.getD 0
def cost (s b : ℕ) := if s = 10 then (if b = 1 then 6 else 3) else 1
def modulus (s : ℕ) := if s = 10 then 35 else 210
def branch (n : ℕ) := if n%210 = 10 ∧ n%9 = 1 then 1 else 0

private theorem down {n : ℕ} (h : n%35=10) (hn : 96<n) :
    (n-4)%35=6 ∧ (n-1)%35=9 := by
  constructor
  · change Nat.ModEq 35 (n-4) 6
    apply Nat.ModEq.add_right_cancel' 4
    rw [Nat.sub_add_cancel (by omega : 4 ≤ n)]
    exact h
  · change Nat.ModEq 35 (n-1) 9
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact h

private theorem special₁ {n : ℕ} (hn : 96 < n) (h4 : ¬4 ∣ n) (h9 : n%9 = 1)
    (hm : n%35 = 10) : (n-4)%35=6 ∧ covers (n-4) 6 ∧ 0 < 6 := by
  have hx := (down hm hn).1
  have hp5 : ¬5 ∣ n-4 := by
    intro h
    have hh := (Nat.dvd_mod_iff (by decide : 5 ∣ 35)).mpr h
    rw [hx] at hh
    exact (by decide : ¬5 ∣ 6) hh
  have hp7 : ¬7 ∣ n-4 := by
    intro h
    have hh := (Nat.dvd_mod_iff (by decide : 7 ∣ 35)).mpr h
    rw [hx] at hh
    exact (by decide : ¬7 ∣ 6) hh
  refine ⟨hx,⟨⟨?_,?_,?_,?_⟩,fun _ => by decide,fun _ => by decide,
    fun h => (hp5 h).elim,fun h => (hp7 h).elim⟩,by decide⟩
  · clear hm hx hp5 hp7 h9; omega
  · clear hm hx hp5 hp7 h4; omega
  · exact fun h => hp5 (dvd_trans (by decide : 5 ∣ 25) h)
  · exact fun h => hp7 (dvd_trans (by decide : 7 ∣ 49) h)

private theorem special₂ {n : ℕ} (hn : 96 < n) (h2 : n%2 = 0) (h9 : n%9 ≠ 1)
    (hm : n%35 = 10) : (n-1)%35=9 ∧ covers (n-1) 3 ∧ 0 < 3 := by
  have hx := (down hm hn).2
  have hp5 : ¬5 ∣ n-1 := by
    intro h
    have hh := (Nat.dvd_mod_iff (by decide : 5 ∣ 35)).mpr h
    rw [hx] at hh
    exact (by decide : ¬5 ∣ 9) hh
  have hp7 : ¬7 ∣ n-1 := by
    intro h
    have hh := (Nat.dvd_mod_iff (by decide : 7 ∣ 35)).mpr h
    rw [hx] at hh
    exact (by decide : ¬7 ∣ 9) hh
  have hp2 : ¬2 ∣ n-1 := by clear hm hx hp5 hp7 h9; omega
  refine ⟨hx,⟨⟨?_,?_,?_,?_⟩,fun h => (hp2 h).elim,fun _ => by decide,
    fun h => (hp5 h).elim,fun h => (hp7 h).elim⟩,by decide⟩
  · exact fun h => hp2 (dvd_trans (by decide : 2 ∣ 4) h)
  · clear hm hx hp5 hp7 h2 hp2; omega
  · exact fun h => hp5 (dvd_trans (by decide : 5 ∣ 25) h)
  · exact fun h => hp7 (dvd_trans (by decide : 7 ∣ 49) h)

set_option maxHeartbeats 500000 in
private theorem params {n : ℕ} (hn : 96 < n) (h : clean n) :
    let s := n%210
    let b := branch n
    let t := mode s b
    let M := modulus s
    let r := (s+210-t)%M
    t < 8 → (s ≠ 10 → ¬2 ∣ r ∧ ¬3 ∣ r ∧ ¬5 ∣ r ∧ ¬7 ∣ r) →
    (n-t)%M = r ∧ covers (n-t) (cost s b) ∧ 0 < cost s b := by
  dsimp only
  by_cases h10 : n%210 = 10
  · have h4 := h.1
    have hm : n%35 = 10 := by
      rw [← Nat.mod_mod_of_dvd n (by decide : 35 ∣ 210),h10]
    have h2 : n%2 = 0 := by
      rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 210),h10]
    by_cases h9 : n%9 = 1
    · intro _ _
      rw [h10,show branch n = 1 by simp [branch,h10,h9]]
      exact special₁ hn h4 h9 hm
    · intro _ _
      rw [h10,show branch n = 0 by simp [branch,h10,h9]]
      exact special₂ hn h2 h9 hm
  · intro ht hr
    have h0 := hr h10
    simp only [modulus,cost,ite_eq_right h10] at h0 ⊢
    let t := mode (n%210) (branch n)
    have hm : (n-t)%210 = (n%210+210-t)%210 := by
      have ht' : t < 8 := ht
      apply Nat.ModEq.add_right_cancel' t
      rw [Nat.sub_add_cancel (by omega : t ≤ n), Nat.sub_add_cancel (by omega : t ≤ n%210+210)]
      exact (show n%210 = (n%210+210)%210 by rw [Nat.add_mod_right,Nat.mod_mod])
    rw [← hm] at h0
    obtain ⟨ha,hb,hc,hd⟩ := h0
    have h2 : ¬2 ∣ n-t := fun h => ha ((Nat.dvd_mod_iff (by decide : 2 ∣ 210)).mpr h)
    have h3 : ¬3 ∣ n-t := fun h => hb ((Nat.dvd_mod_iff (by decide : 3 ∣ 210)).mpr h)
    have h5 : ¬5 ∣ n-t := fun h => hc ((Nat.dvd_mod_iff (by decide : 5 ∣ 210)).mpr h)
    have h7 : ¬7 ∣ n-t := fun h => hd ((Nat.dvd_mod_iff (by decide : 7 ∣ 210)).mpr h)
    refine ⟨hm,⟨⟨?_,?_,?_,?_⟩,fun h => (h2 h).elim,fun h => (h3 h).elim,
      fun h => (h5 h).elim,fun h => (h7 h).elim⟩,by decide⟩
    · exact fun h => h2 (dvd_trans (by decide : 2 ∣ 4) h)
    · exact fun h => h3 (dvd_trans (by decide : 3 ∣ 9) h)
    · exact fun h => h5 (dvd_trans (by decide : 5 ∣ 25) h)
    · exact fun h => h7 (dvd_trans (by decide : 7 ∣ 49) h)

def check (L : List Digit) : Bool :=
  (List.range 210).all fun s =>
    let q := denom s
    (List.range (if s = 10 then 2 else 1)).all fun b =>
      let t := mode s b
      let M := modulus s
      let r := (s+210-t)%M
      (List.range' 1 (q/2)).all fun a =>
        if 2*a = q ∨ 3*a = q then true
        else
          decide (t < 8 ∧ (s ≠ 10 → ¬2 ∣ r ∧ ¬3 ∣ r ∧ ¬5 ∣ r ∧ ¬7 ∣ r)) &&
          paired (constant (cost s b) a q t) t M r (r^11%M) (rowOK s a q L)

theorem sound {n j : ℕ} {L : List Digit} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : check L = true) (he : clean n) : False := by
  have hj' : 96 < j := lt_of_not_ge (fun h' =>
    hbad (E699H1.twelve_mul n 8 j (by decide) hij hj h'))
  obtain ⟨a,ha,ha',heq,h2,h3⟩ := slope hij hj hbad he
  let s := n%210
  let q := denom s
  let t := mode s (branch n)
  have hq : 0 < q := denom_pos _
  have hb : branch n < (if s = 10 then 2 else 1) := by
    unfold branch s
    split <;> split <;> omega
  simp only [check,List.all_eq_true,List.mem_range,List.mem_range'_1] at hc
  have hx := hc s (Nat.mod_lt _ (by decide)) (branch n) hb a ⟨ha,by unfold s; omega⟩
  have hneq : ¬(2*a = denom s ∨ 3*a = denom s) := not_or.mpr ⟨h2,h3⟩
  simp only [ite_eq_right hneq,Bool.and_eq_true,decide_eq_true_eq] at hx
  have ht : t < 8 := hx.1.1
  obtain ⟨hm,hw,hB⟩ := params (by omega : 96 < n) he ht hx.1.2
  have hd := fixed hij hj hbad ht hw hB heq
  have hr := paired_sound (by omega : t < n) hm hd hx.2
  have hdiv : a*n / denom s = j := by
    rw [← heq]
    exact Nat.mul_div_cancel_left _ hq
  have ht' : n%210 = s ∧ clean n ∧ denom s*j = a*n ∧ 96 < j ∧ j ≤ n/2 :=
    ⟨rfl,he,heq,hj',hj⟩
  simp only [rowOK,hdiv,ite_eq_left ht',List.any_eq_true] at hr
  obtain ⟨⟨p,d,k⟩,_,hw⟩ := hr
  simp only [witness,decide_eq_true_eq] at hw
  obtain ⟨hp,hpi,hd',hk,hi',hj''⟩ := hw
  exact hbad ⟨p,hp,hpi,Nat.dvd_gcd
    (E699B3.dvd_choose_of_digit hp (by omega) hd' hi')
    (E699B3.dvd_choose_of_digit hp (by omega) hk hj'')⟩

end Erdos699.Row.Eight
