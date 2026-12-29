module

public import Erdos699.EightGeoSignedPeel
import Mathlib.Tactic.Ring

/-! # Summing linear tests on a family of parallel lines -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.CrossLines
open Polynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Jet where
  u : ℤ
  v : ℤ
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  deriving DecidableEq

def Jet.init (u : ℤ) : Jet := ⟨u,0,0,0,0,0,0,0,0,0⟩

def Jet.plus (a b : Jet) : Jet :=
  ⟨a.u+b.u,a.v+b.v,a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z,
   a.p+b.p,a.q+b.q,a.r+b.r,a.s+b.s⟩

def Jet.inner (a b : Jet) : ℤ :=
  a.u*b.u + a.v*b.v + a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z +
    a.p*b.p + a.q*b.q + a.r*b.r + a.s*b.s

def Form.jet (f : Form) (b : ℤ) : Jet :=
  ⟨f.a,f.b,b*f.b,f.c,b*f.c,b^2*f.c,f.e,b*f.e,b^2*f.e,b^3*f.e⟩

theorem inner_plus (a b c : Jet) : (a.plus b).inner c = a.inner c + b.inner c := by
  simp only [Jet.inner,Jet.plus]
  ring

theorem inner_init (k : ℤ) (a : Jet) : (Jet.init k).inner a = k*a.u := by
  simp [Jet.inner,Jet.init]

abbrev Point := ℤ × ℤ
abbrev Terms := List (Point × ℤ)
def weight (s : Terms) (a : Point) : ℤ :=
  (s.map (fun p => if p.1 = a then p.2 else 0)).sum
def cancel (s : Terms) := s.all fun p => decide (weight s p.1 = 0)
def values (s : Terms) (f : Point → ℤ) := (s.map (fun p => p.2*f p.1)).sum

theorem values_append (s t : Terms) (f : Point → ℤ) :
    values (s++t) f = values s f + values t f := by
  simp [values]

theorem values_zero (s : Terms) (f : Point → ℤ) (hc : cancel s = true) : values s f = 0 := by
  let T := (s.map Prod.fst).toFinset
  have he (l : Terms) (hl : ∀ p ∈ l, p.1 ∈ T) :
      values l f = ∑ a ∈ T, weight l a * f a := by
    induction l with
    | nil => simp [values,weight]
    | cons p l ih =>
      have hm := hl p (by simp)
      have hv := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simp only [values,weight,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] at hv ⊢
      rw [hv]
      congr 1
      rw [Finset.sum_eq_single_of_mem p.1 hm]
      · simp
      · intro b _ h
        simp [Ne.symm h]
  rw [he s (by intro p hp; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp))]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have h : weight s p.1 = 0 := of_decide_eq_true (List.all_eq_true.mp hc _ hp)
  rw [h,zero_mul]

structure Probe where
  i : ℕ
  f : Form

abbrev Batch := List Probe

def jets (off : ℕ → ℤ) : Batch → Jet
  | [] => Jet.init 0
  | a::s => (a.f.jet (off a.i)).plus (jets off s)

def terms (point : ℕ → ℤ → Point) : Batch → Terms
  | [] => []
  | a::s => (a.f.pts.map fun p => (point a.i p.1,p.2)) ++ terms point s

noncomputable section

def Matches (n : ℕ) (b : ℤ) (P : Polynomial ℤ) (k : Jet) : Prop :=
  P.coeff n = k.u ∧ P.coeff (n-1) = k.v+b*k.w ∧
  P.coeff (n-2) = k.x+b*k.y+b^2*k.z ∧
  P.coeff (n-3) = k.p+b*k.q+b^2*k.r+b^3*k.s

theorem single {n : ℕ} (hn : 3 ≤ n) (b : ℤ) (P : Polynomial ℤ) (k : Jet)
    (e : Matches n b P k) (f : Form) :
    f.act n P = (f.jet b).inner k + read P f.pts := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := e
  simp only [Form.act,Jet.inner,Form.jet,high,ite_eq_left (show 0 ≤ n by omega),
    ite_eq_left (show 1 ≤ n by omega),ite_eq_left (show 2 ≤ n by omega),ite_eq_left hn,
    Nat.sub_zero,h₀,h₁,h₂,h₃]
  ring

theorem combine {n : ℕ} (hn : 3 ≤ n) (off : ℕ → ℤ) (point : ℕ → ℤ → Point)
    (eval : Point → ℤ) (P : ℕ → Polynomial ℤ) (k : Jet)
    (e : ∀ i, Matches n (off i) (P i) k) (h : ∀ i x, (P i).eval x = eval (point i x))
    (s : Batch) (hz : ∀ a ∈ s, a.f.act n (P a.i) = 0) :
    (jets off s).inner k + values (terms point s) eval = 0 := by
  induction s with
  | nil => simp [jets,terms,values,inner_init]
  | cons a s ih =>
    have ha := hz a (by simp)
    rw [single hn _ _ _ (e a.i)] at ha
    have hr : read (P a.i) a.f.pts =
        values (a.f.pts.map fun p => (point a.i p.1,p.2)) eval := by
      simp only [read,values,List.map_map,Function.comp_def,h]
    have ht := ih (fun b hb => hz b (List.mem_cons_of_mem _ hb))
    rw [jets,terms,inner_plus,values_append,← hr]
    omega

end
end Erdos699.Peaks.Eight.Quint.Geo.CrossLines
