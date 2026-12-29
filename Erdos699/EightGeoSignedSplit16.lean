module

public import Erdos699.EightGeoSignedMatrix16

/-! # Checking long cut trees in independently reduced subtrees -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
set_option Elab.async false
set_option maxHeartbeats 1400000

structure Job where
  ts : List Test
  e : List Row
  c : List Row
  p : Proof

def Job.accept (a : Job) := run 210 36 a.ts a.e a.c a.p

def Job.step (a : Job) (b : Bool) : Job :=
  match a.p with
  | .split r p q =>
    if b then ⟨a.ts,a.e,r::a.c,p⟩ else ⟨a.ts,a.e,add [-1] (mul (-1) r)::a.c,q⟩
  | _ => a

def Job.advance (a : Job) : ℕ → Job
  | 0 => a
  | k+1 =>
    match a.p with
    | .cut r _ p => Job.advance ⟨a.ts,a.e,r::a.c,p⟩ k
    | _ => a

def Job.beginning (a : Job) : ℕ → Bool
  | 0 => true
  | k+1 =>
    match a.p with
    | .cut r w p => proves 210 36 a.e a.c w r && Job.beginning ⟨a.ts,a.e,r::a.c,p⟩ k
    | _ => true

theorem Job.link (a : Job) (n : ℕ) (h : a.beginning n = true)
    (ht : (a.advance n).accept = true) : a.accept = true := by
  induction n generalizing a with
  | zero => exact ht
  | succ n ih =>
    rcases a with ⟨ts,e,c,p⟩
    cases p with
    | cut r w p =>
      simp only [beginning,Bool.and_eq_true] at h
      simp only [advance] at ht
      rw [accept,run,Bool.and_eq_true]
      exact ⟨h.1,ih _ h.2 ht⟩
    | _ => exact ht

theorem Job.fork (a : Job) (h : (a.step true).accept = true)
    (g : (a.step false).accept = true) : a.accept = true := by
  rcases a with ⟨ts,e,c,p⟩
  cases p with
  | split r p q =>
    rw [accept,run,Bool.and_eq_true]
    exact ⟨h,g⟩
  | _ => exact h

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
