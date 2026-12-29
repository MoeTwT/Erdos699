module

public import Erdos699.JetDegree

/-!
# An intersection bound from simultaneous jets

For two coprime equations at each point retain the jet through order
`m+k-1`. The multiples of the first equation use at most `tri k`
coordinates, those of the second at most `tri m`. The remaining
`m*k` coordinates are bounded by the dimension of the global quotient.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Intersection
open MvPolynomial Module Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {K ι : Type} [Field K]

private theorem cost {U V W Z : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (j : V →ₗ[K] W) (i : U →ₗ[K] V) (a : U →ₗ[K] Z)
    (hj : Function.Surjective j) (h : ∀ x, a x = 0 → j (i x) = 0) :
    finrank K W + finrank K U ≤ finrank K V + finrank K Z + finrank K i.ker := by
  have hk : a.ker ≤ (j.comp i).ker := fun x hx => h x hx
  have hm := Submodule.finrank_mono hk
  have hh : finrank K (j.comp i).ker ≤ finrank K j.ker + finrank K i.ker := by
    have H := i.lift_rank_comap_le j.ker
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
    exact_mod_cast H
  have hz := (LinearMap.range a).finrank_le
  have ha := a.finrank_range_add_finrank_ker
  have hv := j.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hj, finrank_top] at hv
  omega

private def mulSpace (f : Plane K) (N : ℕ) :
    space K (N - f.totalDegree) →ₗ[K] space K N :=
  ((LinearMap.mulLeft K f).domRestrict (space K (N - f.totalDegree))).codRestrict _ (by
    intro g
    change f * (g : Plane K) ∈ space K N
    rcases mem_space.mp g.property with h0 | hg
    · exact mem_space.mpr (Or.inl (by rw [h0, mul_zero]))
    · exact mem_space.mpr (Or.inr ((totalDegree_mul _ _).trans_lt (by omega))))

private def pairMap (f g : Plane K) (N : ℕ) :
    (space K (N - f.totalDegree) × space K (N - g.totalDegree)) →ₗ[K] space K N :=
  (mulSpace f N).coprod (mulSpace g N)

private theorem syzygies {f g : Plane K} (hf : Prime f) (hg : ¬ f ∣ g) (N : ℕ) :
    finrank K (pairMap f g N).ker ≤ tri (N - g.totalDegree - f.totalDegree) := by
  let D := N - g.totalDegree - f.totalDegree
  let P := pairMap f g N
  let u : space K D →ₗ[K] space K (N - g.totalDegree) := mulSpace f _
  let v : space K D →ₗ[K] space K (N - f.totalDegree) := by
    have he : D = N - f.totalDegree - g.totalDegree := by unfold D; omega
    exact ((LinearMap.mulLeft K g).domRestrict (space K D)).codRestrict _ (by
      intro q
      change g * (q : Plane K) ∈ space K (N - f.totalDegree)
      rcases mem_space.mp q.property with h0 | h
      · exact mem_space.mpr (Or.inl (by rw [h0, mul_zero]))
      exact mem_space.mpr (Or.inr ((totalDegree_mul _ _).trans_lt (by omega))))
  let r : space K D →ₗ[K] P.ker := ((-v).prod u).codRestrict _ (by
    intro x
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f * (-(g * (x : Plane K))) + g * (f * (x : Plane K)) = 0
    ring)
  have hr : Function.Surjective r := by
    rintro ⟨⟨a,b⟩,hab⟩
    have he : f * (a : Plane K) + g * (b : Plane K) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hab)
    have hv : f ∣ g * (b : Plane K) := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨q,hq⟩ := (hf.dvd_or_dvd hv).resolve_left hg
    have hmem : q ∈ space K D := by
      by_cases h0 : q = 0
      · exact mem_space.mpr (Or.inl h0)
      have hb := mem_space.mp b.property
      rw [hq,totalDegree_mul_of_isDomain hf.ne_zero h0] at hb
      exact mem_space.mpr (Or.inr (by
        have ha := hb.resolve_left (mul_ne_zero hf.ne_zero h0)
        unfold D
        omega))
    refine ⟨⟨q,hmem⟩,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext hq.symm))⟩
    change -(g*q) = (a : Plane K)
    apply mul_left_cancel₀ hf.ne_zero
    rw [hq] at he
    rw [eq_neg_of_add_eq_zero_left he]
    ring
  have ke := LinearMap.finrank_le_finrank_of_surjective hr
  rw [space_dim] at ke
  exact ke

private theorem apart {x y : Fin 2 → K} (h : x ≠ y) :
    IsCoprime (pointIdeal x) (pointIdeal y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let f : Plane K := (X i - C (x i)) * C (y i - x i)⁻¹
  have hf : eval x f = 0 := by simp [f]
  have hg : eval y f = 1 := by
    simp only [f,map_mul,map_sub,eval_X,eval_C]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hi.symm)
  exact Ideal.isCoprime_iff_exists.mpr ⟨f,RingHom.mem_ker.mpr hf,1-f,
    RingHom.mem_ker.mpr (by rw [map_sub,map_one,hg,sub_self]),add_sub_cancel _ _⟩

variable [Fintype ι]

private theorem jets_dim (p : ι → Fin 2 → K) (b : ι → ℕ) :
    finrank K ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ b i) =
      ∑ i, tri (b i) := by
  exact (Module.finrank_pi_fintype K
    (M := fun i => Plane K ⧸ pointIdeal (p i) ^ b i)).trans
    (Finset.sum_congr rfl fun i _ => point_dim (p i) (b i))

private theorem eventual (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (b : ι → ℕ) (D : ℕ) : ∃ N, D ≤ N ∧ Function.Surjective (jets p b N) := by
  classical
  let W := (i : ι) → Plane K ⧸ pointIdeal (p i) ^ b i
  let B := Module.finBasis K W
  have hc : Pairwise (Function.onFun IsCoprime (fun i => pointIdeal (p i) ^ b i)) :=
    fun _ _ h => (apart (hp.ne h)).pow
  have hx (w : W) : ∃ f : Plane K, ∀ i, Ideal.Quotient.mk (pointIdeal (p i) ^ b i) f = w i := by
    choose y hy using fun i => Ideal.Quotient.mk_surjective (w i)
    obtain ⟨f,hf⟩ := Ideal.exists_forall_sub_mem_ideal hc y
    exact ⟨f,fun i => (Ideal.Quotient.eq.mpr (hf i)).trans (hy i)⟩
  choose f hf using fun i => hx (B i)
  let N := D + (∑ i, (f i).totalDegree) + 1
  refine ⟨N,by unfold N; omega,LinearMap.range_eq_top.mp ?_⟩
  refine top_unique ?_
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : (f i).totalDegree < N := by
    have ht := single_le_sum (s:=univ) (f:=fun i => (f i).totalDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold N
    omega
  exact ⟨⟨f i,mem_space.mpr (Or.inr hi)⟩,funext (hf i)⟩

private theorem tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  have h : 2 * tri (a+b) = 2 * (tri a + tri b + a*b) := by
    simp only [Nat.mul_add, two_mul_tri]
    ring
  omega

private theorem global_dim (N d e : ℕ) (hn : d + e ≤ N) :
    tri N + tri (N-e-d) = tri (N-d) + tri (N-e) + d*e := by
  let a := N-e-d
  have h₁ : N-d = a+e := by unfold a; omega
  have h₂ : N-e = a+d := by unfold a; omega
  have h₃ : N = a+d+e := by unfold a; omega
  rw [h₁,h₂,Nat.add_sub_cancel]
  change tri N + tri a = _
  rw [h₃,tri_add,tri_add,tri_add]
  ring

theorem bound (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (m k : ι → ℕ) {f g : Plane K} (hf : Prime f) (hg : ¬ f ∣ g)
    (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i)
    (hk : ∀ i, g ∈ pointIdeal (p i) ^ k i) :
    (∑ i, m i * k i) ≤ f.totalDegree * g.totalDegree := by
  let b (i : ι) := m i + k i
  obtain ⟨N,hN,hj⟩ := eventual p hp b (f.totalDegree + g.totalDegree)
  let a := (jets p k (N-f.totalDegree)).prodMap (jets p m (N-g.totalDegree))
  have he (x) (hx : a x = 0) : jets p b N (pairMap f g N x) = 0 := by
    funext i
    have hu : (x.1 : Plane K) ∈ pointIdeal (p i) ^ k i :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.fst hx) i)
    have hv : (x.2 : Plane K) ∈ pointIdeal (p i) ^ m i :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.snd hx) i)
    change Ideal.Quotient.mk (pointIdeal (p i) ^ b i)
      (f * (x.1 : Plane K) + g * (x.2 : Plane K)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h₁ := Ideal.mul_mem_mul (hm i) hu
    have h₂ := Ideal.mul_mem_mul (hk i) hv
    rw [← pow_add] at h₁ h₂
    rw [Nat.add_comm] at h₂
    exact add_mem h₁ h₂
  have hc := cost _ _ _ hj he
  rw [finrank_prod,finrank_prod,jets_dim,jets_dim,jets_dim,space_dim,space_dim,space_dim] at hc
  have hdim := global_dim N f.totalDegree g.totalDegree hN
  have hsy := syzygies hf hg N
  have total : (∑ i, tri (b i)) = (∑ i, tri (m i)) + (∑ i, tri (k i)) + ∑ i, m i*k i := by
    simp only [b,tri_add,sum_add_distrib]
  rw [total] at hc
  unfold tri at *
  omega

theorem auxiliary (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (m k : ι → ℕ) {f : Plane K} (hf : Prime f)
    (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i)
    {e : ℕ} (he : e < f.totalDegree) (hc : (∑ i, tri (k i)) < tri (e+1)) :
    (∑ i, m i * k i) ≤ f.totalDegree * e := by
  let j := jets p k (e+1)
  have hdim : finrank K ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ k i) <
      finrank K (space K (e+1)) := by
    rw [jets_dim,space_dim]
    exact hc
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=j) hdim)
  have hz : (g : Plane K) ≠ 0 := fun h => hne (Subtype.ext h)
  have hd := Nat.le_of_lt_succ ((mem_space.mp g.property).resolve_left hz)
  have hoff : ¬ f ∣ (g : Plane K) :=
    fun h => he.not_ge ((totalDegree_le_of_dvd_of_isDomain h hz).trans hd)
  refine (bound p hp m k hf hoff hm ?_).trans (Nat.mul_le_mul_left _ hd)
  intro i
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hg) i)

end Erdos699.JetCover.Intersection
