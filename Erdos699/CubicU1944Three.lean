module

public import Erdos699.CubicU1944Sieve

/-!
# The factor-three branch

The intermediate lists are exact kernel-checked equalities. Splitting the
computation here keeps peak memory down during verification and replay.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1944.Sieve

private def finish (r : Box) : Plan → Box
  | [] => r
  | (_,k)::p => finish (refineBox r k) p

private theorem split_run (s : Bool) (r : Box) (l : List Box) (p q : Plan) :
    run s r l (p ++ q) = run s (finish r p) (run s r l p) q := by
  induction p generalizing r l with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [List.cons_append,run,finish]
    exact ih _ _

set_option maxHeartbeats 32000000
set_option maxRecDepth 40000

private def part1 : Plan := [
    (2,1,2,1),(4,1,2,2),(8,2,2,1),(16,2,2,2),(3,3,3,3),
    (7,4,1,4),(32,1,2,1),(193,4,1,4)]

private def survivors1 : List Box := [
    (56,2,110),(152,2,14),(44,50,142),(140,50,46),(44,18,78),
    (140,18,174),(56,66,46),(152,66,142),(44,82,14),(140,82,110),
    (56,34,174),(152,34,78),(50,2,56),(146,2,152),(50,66,184),
    (146,66,88),(50,34,120),(146,34,24),(29,62,164),(125,62,68),
    (29,30,100),(125,30,4),(29,94,36),(125,94,132),(11,62,2),
    (107,62,98),(11,30,130),(107,30,34),(11,94,66),(107,94,162),
    (44,54,125),(140,54,29),(8,54,57),(104,54,153),(44,22,61),
    (140,22,157),(8,22,185),(104,22,89),(8,86,121),(104,86,25),
    (44,86,189),(140,86,93),(65,50,11),(161,50,107),(65,18,139),
    (161,18,43),(65,82,75),(161,82,171),(35,50,29),(131,50,125),
    (95,2,93),(191,2,189),(35,18,157),(131,18,61),(95,66,29),
    (191,66,125),(95,34,157),(191,34,61),(35,82,93),(131,82,189)]

private theorem check1 : run true (1,1,1) [(0,0,0)] part1 = survivors1 := by
  decide +kernel

private def part2 : Plan := [
    (64,1,2,1),(241,5,5,5),(11,1,1,1),(31,1,1,1),(128,1,2,1),
    (256,1,2,1)]

private def survivors2 : List Box := [
    (479,1922,477),(959,1922,957),(479,642,797),(959,642,317),(479,3202,157),
    (959,3202,637)]

private theorem check2 : run true (192,96,192) survivors1 part2 = survivors2 := by
  decide +kernel

private def part3 : Plan := [
    (43,7,7,7),(13,1,1,1),(211,1,1,1),(17,3,3,3),(127,1,1,1)]

private def block1 : List Box :=
  [(3359,13442,3357),(3359,13442,10077),(3359,40322,3357),(3359,40322,16797),(3359,67202,10077),(3359,67202,16797)]

private def block2 : List Box :=
  [(10079,13442,3357),(10079,13442,16797),(10079,40322,10077),(10079,40322,16797),(10079,67202,3357),(10079,67202,10077)]

private def block3 : List Box :=
  [(16799,13442,10077),(16799,13442,16797),(16799,40322,3357),(16799,40322,10077),(16799,67202,3357),(16799,67202,16797)]

private def block4 : List Box :=
  [(6719,13442,6717),(6719,13442,20157),(6719,40322,13437),(6719,40322,20157),(6719,67202,6717),(6719,67202,13437)]

private def block5 : List Box :=
  [(13439,13442,13437),(13439,13442,20157),(13439,40322,6717),(13439,40322,13437),(13439,67202,6717),(13439,67202,20157)]

private def block6 : List Box :=
  [(20159,13442,6717),(20159,13442,13437),(20159,40322,6717),(20159,40322,20157),(20159,67202,13437),(20159,67202,20157)]

private def survivors3 : List Box :=
  block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ block6))))

private theorem check3 : run true (960,3840,960) survivors2 part3 = survivors3 := by
  decide +kernel

private def part4 : Plan := [
    (23041,8,1,8)]

private theorem combine (l r : List Box)
    (hl : run true (20160,80640,20160) l part4 = [])
    (hr : run true (20160,80640,20160) r part4 = []) :
    run true (20160,80640,20160) (l ++ r) part4 = [] := by
  simp only [part4,run,stage,List.flatMap_append,List.filter_append] at hl hr ⊢
  rw [hl,hr]
  rfl

private theorem last1 : run true (20160,80640,20160) block1 part4 = [] := by
  decide +kernel

private theorem last2 : run true (20160,80640,20160) block2 part4 = [] := by
  decide +kernel

private theorem last3 : run true (20160,80640,20160) block3 part4 = [] := by
  decide +kernel

private theorem last4 : run true (20160,80640,20160) block4 part4 = [] := by
  decide +kernel

private theorem last5 : run true (20160,80640,20160) block5 part4 = [] := by
  decide +kernel

private theorem last6 : run true (20160,80640,20160) block6 part4 = [] := by
  decide +kernel

private theorem check4 : run true (20160,80640,20160) survivors3 part4 = [] :=
  combine _ _ last1 (combine _ _ last2 (combine _ _ last3
    (combine _ _ last4 (combine _ _ last5 last6))))

theorem empty_three : run true (1,1,1) [(0,0,0)] full = [] := by
  change run true (1,1,1) [(0,0,0)] (part1 ++ (part2 ++ (part3 ++ part4))) = []
  rw [split_run, check1]
  change run true (192,96,192) survivors1 (part2 ++ (part3 ++ part4)) = []
  rw [split_run, check2]
  change run true (960,3840,960) survivors2 (part3 ++ part4) = []
  rw [split_run, check3]
  exact check4

end Erdos699I3.Hessian.U1944.Sieve
