module

public import Erdos699.EightAPFifteen
public import Erdos699.EightAPBridge
public import Erdos699.NineCombine
public import Erdos699.EightEarlyAPOddMass55_118_1Bound

/-!
# Four simultaneous caps at a shared midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FifteenRows
open Slots Nine Nine.Combine AP AP.Interval Erdos699.Seven.JointPade

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000

private theorem route {n m i j l : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di3 : top n 8 3 ∣ n-i) (di5 : top n 8 5 ∣ n-i)
    (dj : top n 8 7 ∣ n-j) (dl : top n 8 2 ∣ n-l) :
    levels n = Quad.pack (low 8 1000000 n) := by
  have he {p t : ℕ} (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
      low 9 1000000 n p = low 8 1000000 n p := by
    unfold low levelAt top
    rw [ninth_eq him hm hbad hp ht hd]
  simp only [levels, Quad.pack, he (by decide) hl dl, he (by decide) hi di3,
    he (by decide) hi di5, he (by decide) hj dj]

private def input2329 : CostRow :=
  ⟨3,7,2,112,173,519,227292,621859,664532,
   12718228212127407596740439969484820932664410252219978638451114295509409404406799452822555925124271947370395489870897751704957583721388559494711601357137355892362895163562802426267773219894054460008554489394925312007314201426461145956352,
   561532767756275374434722057891093522798951600604208166136110332031855149954296532127948613259653227938721668432635546009812942192131808224215681726927432594222919380815481782709374819637819061518213427980212233897544048642662234820101071523153015245920675361165629360599521539214549433495125386108072081562270985542860217855183829300084143272790183154005775846028908355751615767406533209664561301138571815093,
   128040,10892,1734347⟩

private theorem valid2329 : input2329.valid := by decide +kernel

def cut2329 : Combine.Row := ⟨⟨1,1,1,1⟩, ⟨664532,227292,332978,621859⟩, 1734347⟩

theorem bound2329 {n m i j l : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di3 : top n 8 3 ∣ n-i) (di5 : top n 8 5 ∣ n-i)
    (dj : top n 8 7 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) : cut2329.holds (levels n) := by
  rw [route him hm hbad hi hj hl di3 di5 dj dl]
  simp only [cut2329, Combine.Row.holds, Combine.Row.value, Quad.pack, one_mul]
  exact Fifteen.sound (u:=input2329) (s:=⟨56,-15,3,7,1,1,3⟩) (Y:=225) (W:=118) (cap5:=332978)
    rfl rfl rfl (by decide +kernel) (by decide +kernel) bound55_118_1 (by decide +kernel)
    valid2329 (large him hm hbad) hi hj hl di3 di5 dj dl hap hne

end Erdos699.Peaks.Eight.FifteenRows
