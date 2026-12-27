module

public import Erdos699.EightAPEvenGain
public import Erdos699.EightAPBridge
public import Erdos699.NineCombine
public import Erdos699.EightEvenMask1_2_1Bound
public import Erdos699.EightEvenMask4_5_3Bound
public import Erdos699.EightEvenMask7_12_6Bound

/-!
# Truncated estimates with the prime 2 at the midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.EvenGainRows
open Slots Nine AP AP.Interval

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000

private theorem route {n m s2 s3 s7 a b d C : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (h : min (low 8 1000000 n 2) a + min (low 8 1000000 n 3) b +
         min (low 8 1000000 n 7) d < C) :
    (⟨⟨1,1,0,1⟩, ⟨a,b,0,d⟩, C⟩ : Combine.Row).holds (levels n) := by
  have he {p t : ℕ} (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
      low 9 1000000 n p = low 8 1000000 n p := by
    unfold low levelAt top
    rw [ninth_eq him hm hbad hp ht hd]
  simpa only [Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul,
    zero_mul, min_self, add_zero, he (by decide) h2 d2, he (by decide) h3 d3,
    he (by decide) h7 d7] using h

private def input39 : CostRow :=
  ⟨2,3,7,450,270,135,571065,543070,480955,
   1627933211152308172382776316094057079381044512284157265721742629825204403764070329961287158415906809263410622703474912218234570716337735615323084973713581554222450580936038710562274972146438970881094974642550439936936217782587026682413056,
   15696546397355347276337231079978197336414216330872528107730172830206637787342183014557362955850049911219116207662370302649227902945478430996732832740857011238326824330989206953013518556436448456440080326449118049191025121385503090685446449193478660370924137382483296962203410467442101558842495187212385686159370653023484848595128630926751436391271646498205173687501249501865,
   126903,10085,1573274⟩

private theorem valid39 : input39.valid := by decide +kernel

def cut39 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨571065,543070,0,480955⟩, 1573274⟩

theorem bound39 {n m s2 s3 s7 : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) : cut39.holds (levels n) := by
  apply route him hm hbad h2 h3 h7 d2 d3 d7
  exact EvenGain.sound (u:=input39) (i:=s2) (j:=s3) (l:=s7) evenBound1_2_1
    (by decide +kernel) valid39 (large him hm hbad) h2 h3 h7 d2 d3 d7 hap hne

private def input88 : CostRow :=
  ⟨2,3,7,476,266,133,658367,583125,516429,
   44125218104815898389829825659447310364864904872680898823178155169729591099393726561029280015550468702670279148410687446533176513529349858556664892007608532912981188929417439383947376132698492620683708741856789536964608,
   728139470617441477046846146110131074646302269054523186482690110822729196083595385740686469713598703308043802427009919679046121677246478432791824432453394125070134151843505394081590787963048156803161574196737483153395992546429258148682472134043156583788380013369040093969244615192344653108380767406872993913604134247899307365335888899858869271874929126198403918263321,
   138312,9077,1681020⟩

private theorem valid88 : input88.valid := by decide +kernel

def cut88 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨658367,583125,0,516429⟩, 1681020⟩

theorem bound88 {n m s2 s3 s7 : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) : cut88.holds (levels n) := by
  apply route him hm hbad h2 h3 h7 d2 d3 d7
  exact EvenGain.sound (u:=input88) (i:=s2) (j:=s3) (l:=s7) evenBound7_12_6
    (by decide +kernel) valid88 (large him hm hbad) h2 h3 h7 d2 d3 d7 hap hne

private def input148 : CostRow :=
  ⟨2,3,7,480,216,108,895522,638716,565661,
   224945689727159819140526925384299092943484855915095831655037778630591879033574393515952034305194542857496045531676044756160413302774714984450425759043258192756736,
   1236299822219086376087918685306424098626055680958401584317253247701782717957496590349810602062114972078493364207829155931263481849090808164145207789616716218918920202334592877163662301011808256088956771006404360194967012005720238646671694907988520967035635440412994217317307067274163415525120598992456738625,
   186567,5665,1897056⟩

private theorem valid148 : input148.valid := by decide +kernel

def cut148 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨895522,638716,0,565661⟩, 1897056⟩

theorem bound148 {n m s2 s3 s7 : ℕ} (him : 8 < m) (hm : m ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose m))
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) : cut148.holds (levels n) := by
  apply route him hm hbad h2 h3 h7 d2 d3 d7
  exact EvenGain.sound (u:=input148) (i:=s2) (j:=s3) (l:=s7) evenBound4_5_3
    (by decide +kernel) valid148 (large him hm hbad) h2 h3 h7 d2 d3 d7 hap hne

end Erdos699.Peaks.Eight.EvenGainRows
