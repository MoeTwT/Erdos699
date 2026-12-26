module

public import Erdos699.NineJoint
public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenGcd1_2_2
import all Erdos699.NineJoint
import all Erdos699.SevenJointPade

/-!
# Simultaneous squares at the middle of an arithmetic progression

The coprime truncated powers for 2 and 5 both divide the same square.
The 3- and 7-parts use the product of the two endpoints. In particular,
the factorization 21 = 20 + 1 gives weights (2,1,2,1).
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Middle
open Slots Erdos699.Seven.JointPade

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def certified (r : Seed) (u v w t a b c d : ℕ) : Prop :=
  r.numeric 1000000 2 100000000 (3^v * 7^t) (2^u * 5^w) ((b+d)+(a+c)) ∧
  (Cost.mk 2 u a).ok r.H (r.x+r.y) 2000000 ∧
  (Cost.mk 3 v b).ok r.H (r.x+r.z) 2000000 ∧
  (Cost.mk 5 w c).ok r.H (r.x+r.y) 2000000 ∧
  (Cost.mk 7 t d).ok r.H (r.x+r.z) 2000000

instance (r : Seed) (u v w t a b c d : ℕ) : Decidable (certified r u v w t a b c d) := by
  unfold certified
  infer_instance

variable {n : ℕ} {pos : ℕ → ℕ}

theorem sound {r : Seed} {u v w t a b c d : ℕ} (hr : certified r u v w t a b c d)
    (hc : r.common) (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p)
    (h25 : pos 2 = pos 5) (hap : pos 3 + pos 7 = pos 2 + pos 2) :
    let f := low 9 1000000 n
    min (2 * f 2) a + min (f 3) b + min (2 * f 5) c + min (f 7) d < r.C := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 9) hn9
  obtain ⟨hs,h2,h3,h5,h7⟩ := hr
  obtain ⟨R₂,u₂,p₂,x₂⟩ :=
    Side.produce (s := .square ⟨2,u,a⟩) (e := r.x+r.y) hn' hd hs h2
  obtain ⟨R₅,u₅,p₅,x₅⟩ :=
    Side.produce (s := .square ⟨5,w,c⟩) (e := r.x+r.y) hn' hd hs h5
  obtain ⟨R,uR,pR,xR⟩ :=
    Side.produce (s := .two ⟨3,v,b⟩ ⟨7,t,d⟩) (e := r.x+r.z) hn' hd hs
      (show (Side.two ⟨3,v,b⟩ ⟨7,t,d⟩).ok r.H (r.x+r.z) 2000000 from ⟨h3,h7⟩)
  have hcop : Nat.Coprime R₂ R₅ :=
    Nat.Coprime.of_dvd p₂ p₅ (((by decide : Nat.Coprime 2 5).pow u w).pow _ _)
  change R₂ ∣ (n - pos 2) * (n - pos 2) at x₂
  change R₅ ∣ (n - pos 5) * (n - pos 5) at x₅
  change R ∣ (n - pos 3) * (n - pos 7) at xR
  rw [← h25] at x₅
  have hY := hcop.mul_dvd_of_dvd_of_dvd x₂ x₅
  have hB : R₂ * R₅ ∣ (2^u * 5^w)^((r.x+r.y)*(r.idx n 2+1)+1) := by
    rw [mul_pow]
    exact mul_dvd_mul p₂ p₅
  have lt (p : ℕ) : pos p < n := (ht p).trans_le hn9
  have lt12 (p : ℕ) : pos p < 12 := (ht p).trans (by decide)
  have hy : 0 < (n - pos 2) * (n - pos 2) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (lt 2)) (Nat.sub_pos_of_lt (lt 2))
  have hyn : (n - pos 2) * (n - pos 2) ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have hxy := product_bound (lt 3) (lt 7) (lt 2) (lt 2) (lt12 2) (lt12 2) hap
  have hyx := product_bound (lt 2) (lt 2) (lt 3) (lt 7) (lt12 3) (lt12 7) hap.symm
  have hu := Seed.separate hn hs hc hy hyn hxy hyx (uR.mul (u₂.mul u₅)) pR hB xR hY
  let f := low 9 1000000 n
  have hperm (i j k l : ℕ) : i + j + k + l = (j + l) + (i + k) := by ac_rfl
  calc
    _ = (min (f 3) b + min (f 7) d) + (min (2 * f 2) a + min (2 * f 5) c) :=
      hperm (min (2 * f 2) a) (min (f 3) b) (min (2 * f 5) c) (min (f 7) d)
    _ < r.C := hu

def seed0 : Seed :=
  ⟨21,20,1,21,42,42,1000,102515,42258,
   232445067013559779798502464717709622928477042623297,
   10085926108575015378993578319478664620018430099520391981556009822703171863621178821030364405559689470572168493065869320393162260051259512376268697314229512602837353,
   43433969859616918982846701867633160751527132079551439388171830243676516395659534987337049516418297043470288509011,
   5130302264005,534509,195382068,
   51673176244012272376872231170150902920315330727382373563256408118916394290006184190103847042735002477518769335366938929665952198703106485549342152929940543,
   2188,2747099⟩

theorem checked0 : certified seed0 2 1 1 1 673482 533721 781888 945351 := by
  decide +kernel

theorem common0 : seed0.common :=
  Fourteen.common_from seed0 Fourteen.Factors.f1_2_2 (by decide +kernel)

theorem cut0_holds
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p)
    (h25 : pos 2 = pos 5) (hap : pos 3 + pos 7 = pos 2 + pos 2) :
    let f := low 9 1000000 n
    min (2 * f 2) 673482 + min (f 3) 533721 + min (2 * f 5) 781888 + min (f 7) 945351 < 2747099 :=
  sound checked0 common0 hn hn9 ht hd h25 hap

end Erdos699.Peaks.Nine.Middle
