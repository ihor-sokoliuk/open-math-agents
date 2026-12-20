import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2

/-!
Credit: @ihor-sokoliuk. Implement the finite clopen partition strategy
in the opening comment of the parent reduction. A compactness argument
on pairs gives bounded detection of distinct colors in the future. This
uses pointwise return only, with no equicontinuity or uniform recurrence.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H1_R1

open Set Metric Filter Topology Function

/-- Local degree input. Clopen pieces of a compact fiber carry a finitely
additive integer weight, of total mass one and invariant under the restriction
of T whenever this restriction maps the fiber onto itself. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ f T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContinuousOn f (closedBall c r) → ContinuousOn T (closedBall c r) →
    InjOn T (closedBall c r) →
    (∀ x ∈ closedBall c r, dist (f x) x ≤ r / 8 ∧ dist (T x) x ≤ r / 8) →
    (∀ x ∈ ball c (r / 2), f (T x) = f x) →
    ∀ y ∈ ball c (r / 4),
      let K := {x ∈ closedBall c r | f x = y}
      IsTotallyDisconnected K →
      ∀ S : K → K, (∀ x : K, (S x).val = T x.val) → Surjective S →
      ∃ μ : Set K → ℤ, μ ∅ = 0 ∧ μ univ = 1 ∧
        (∀ U V, IsClopen U → IsClopen V → Disjoint U V → μ (U ∪ V) = μ U + μ V) ∧
        (∀ U, IsClopen U → μ (S ⁻¹' U) = μ U)

/-- An invariant integral weight on a finite permutation without fixed
points has total mass divisible by p when every orbit returns at a p-power. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (I : Type) [Fintype I] (σ : Equiv.Perm I),
    (∀ i, σ i ≠ i) → (∀ i, ∃ k : ℕ, σ^[p^k] i = i) →
    ∀ w : I → ℤ, (∀ i, w (σ i) = w i) → (p : ℤ) ∣ ∑ i, w i

variable {X : Type} [TopologicalSpace X] {I : Type} [TopologicalSpace I] [DiscreteTopology I]

lemma returns {p : ℕ} {S : X → X}
    (recurs : ∀ x, Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x))
    {c : X → I} (hc : Continuous c) (x : X) :
    ∀ᶠ k : ℕ in atTop, c (S^[p^k] x) = c x := by
  exact ((hc.tendsto x).comp (recurs x)).eventually
    ((isOpen_discrete ({c x} : Set I)).eventually_mem (mem_singleton _))

lemma onto [CompactSpace X] [T2Space X] {p : ℕ} (hp : p.Prime)
    {S : X → X} (hs : Continuous S)
    (recurs : ∀ x, Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x)) : Surjective S := by
  intro x
  apply (isCompact_range hs).isClosed.mem_of_tendsto (recurs x)
  filter_upwards with k
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
  exact ⟨S^[m] x, by rw [hm, iterate_succ_apply']⟩

lemma coloring [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {S : X → X} (hs : Continuous S) (free : ∀ x, S x ≠ x) :
    ∃ (t : Finset X) (c : X → (t → Bool)), Continuous c ∧ ∀ x, c (S x) ≠ c x := by
  classical
  choose U closed inside outside using
    (fun x : X => exists_isClopen_of_totally_separated (Ne.symm (free x)))
  let V := fun x => U x ∩ S ⁻¹' (U x)ᶜ
  have ho (x) : IsOpen (V x) :=
    (closed x).isOpen.inter ((closed x).isClosed.isOpen_compl.preimage hs)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x, inside x, outside x⟩)
  refine ⟨t, fun x i => (U i.val).boolIndicator x,
    continuous_pi (fun i => (continuous_boolIndicator_iff_isClopen _).mpr (closed i.val)), ?_⟩
  intro x eq
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have e : (U i).boolIndicator (S x) = (U i).boolIndicator x := congrFun eq ⟨i, hi⟩
  rw [((U i).notMem_iff_boolIndicator _).mp h.2, ((U i).mem_iff_boolIndicator _).mp h.1] at e
  contradiction

lemma detection [CompactSpace X] {p : ℕ} (hp : p.Prime) {S : X → X} (hs : Continuous S)
    (recurs : ∀ x, Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x))
    {c : X → I} (hc : Continuous c) :
    ∃ M : ℕ, ∀ x y, (∀ j < M, c (S^[j] (S x)) = c (S^[j] (S y))) → c x = c y := by
  let E : Set (X × X) := {z | c z.1 = c z.2}
  let D := fun j : ℕ => {z : X × X | c (S^[j] (S z.1)) ≠ c (S^[j] (S z.2))}
  let U := fun m : ℕ => E ∪ ⋃ j < m, D j
  have eopen : IsOpen E :=
    (isOpen_discrete {z : I × I | z.1 = z.2}).preimage
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  have dopen (j) : IsOpen (D j) := by
    have h := hc.comp ((hs.iterate j).comp hs)
    exact (isOpen_discrete {z : I × I | z.1 ≠ z.2}).preimage
      ((h.comp continuous_fst).prodMk (h.comp continuous_snd))
  have uopen (m) : IsOpen (U m) := eopen.union (isOpen_biUnion (fun j _ => dopen j))
  have cover : univ ⊆ ⋃ m, U m := by
    rintro ⟨x,y⟩ _
    by_cases eq : c x = c y
    · exact mem_iUnion.mpr ⟨0, Or.inl eq⟩
    obtain ⟨k,hx,hy⟩ := ((returns recurs hc x).and (returns recurs hc y)).exists
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
    rw [hm, iterate_succ_apply] at hx hy
    exact mem_iUnion.mpr ⟨m+1, Or.inr (mem_iUnion₂.mpr
      ⟨m, Nat.lt_succ_self _, fun h => eq (hx.symm.trans (h.trans hy))⟩)⟩
  have mono : Monotone U := by
    intro a b hab z hz
    rcases hz with eq | bad
    · exact Or.inl eq
    obtain ⟨j, hj, diff⟩ := mem_iUnion₂.mp bad
    exact Or.inr (mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le hj hab, diff⟩)
  obtain ⟨M, hM⟩ := isCompact_univ.elim_directed_cover U uopen cover mono.directed_le
  refine ⟨M, ?_⟩
  intro x y h
  rcases hM (mem_univ (x,y)) with eq | bad
  · exact eq
  obtain ⟨j, hj, diff⟩ := mem_iUnion₂.mp bad
  exact (diff (h j hj)).elim


/-- The first M+1 colors define an equivalence respected in both directions.
Once backward propagation is known, simultaneous recurrence at just two points
is enough for forward propagation. -/
lemma windows [CompactSpace X] {p : ℕ} (hp : p.Prime) {S : X → X} (hs : Continuous S)
    (recurs : ∀ x, Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x))
    {c : X → I} (hc : Continuous c) (sep : ∀ x, c (S x) ≠ c x) :
    ∃ (M : ℕ) (W : X → (Fin (M+1) → I)), Continuous W ∧
      (∀ x, W (S x) ≠ W x) ∧ ∀ x y, W (S x) = W (S y) ↔ W x = W y := by
  obtain ⟨M, det⟩ := detection hp hs recurs hc
  let W := fun (x : X) (i : Fin (M+1)) => c (S^[i.val] x)
  have cw : Continuous W := continuous_pi (fun i => hc.comp (hs.iterate _))
  have back (x y : X) (he : W (S x) = W (S y)) : W x = W y := by
    funext i
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact det x y (fun j hj => congrFun he ⟨j, by omega⟩)
    | succ i => exact congrFun he ⟨i, by omega⟩
  have earlier (m : ℕ) (x y : X) (he : W (S^[m] x) = W (S^[m] y)) : W x = W y := by
    induction m generalizing x y with
    | zero => exact he
    | succ m ih => exact back x y (ih (S x) (S y) he)
  refine ⟨M, W, cw, fun x e => sep x (congrFun e 0), fun x y => ⟨back x y, ?_⟩⟩
  intro eq
  obtain ⟨k,hx,hy⟩ := ((returns recurs cw x).and (returns recurs cw y)).exists
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
  rw [hm, iterate_succ_apply] at hx hy
  exact earlier m _ _ (hx.trans (eq.trans hy.symm))

lemma partition [Fintype I] (q : X → I) (hq : Continuous q)
    (μ : Set X → ℤ) (zero : μ ∅ = 0)
    (add : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → μ (U ∪ V) = μ U + μ V) :
    (∑ i, μ (q ⁻¹' {i})) = μ univ := by
  classical
  have cl (A : Set I) : IsClopen (q ⁻¹' A) :=
    ⟨(isClosed_discrete A).preimage hq, (isOpen_discrete A).preimage hq⟩
  have aux (s : Finset I) : (∑ i ∈ s, μ (q ⁻¹' {i})) = μ (q ⁻¹' (s : Set I)) := by
    induction s using Finset.induction_on with
    | empty => simp [zero]
    | @insert i s hi ih =>
      have dis : Disjoint (q ⁻¹' {i}) (q ⁻¹' (s : Set I)) := by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact hi ((show q x = i from hx) ▸ (show q x ∈ s from hs))
      rw [Finset.sum_insert hi, ih, Finset.coe_insert, ← singleton_union, preimage_union,
        add _ _ (cl _) (cl _) dis]
  simpa using aux Finset.univ

lemma obstruction (finiteMass : H2) [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {p : ℕ} (hp : p.Prime) {S : X → X} (hs : Continuous S)
    (recurs : ∀ x, Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x))
    (μ : Set X → ℤ) (zero : μ ∅ = 0) (one : μ univ = 1)
    (add : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → μ (U ∪ V) = μ U + μ V)
    (inv : ∀ U, IsClopen U → μ (S ⁻¹' U) = μ U) :
    ∃ x, S x = x := by
  classical
  by_contra! free
  obtain ⟨t, c, hc, sep⟩ := coloring hs free
  obtain ⟨M, W, cw, moves, both⟩ := windows hp hs recurs hc sep
  let J := Set.range W
  let q : X → J := fun x => ⟨W x, x, rfl⟩
  have cq : Continuous q := cw.subtype_mk _
  have sur : Surjective q := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨rep, sec⟩ := sur.hasRightInverse
  let F : J → J := fun i => q (S (rep i))
  have eq (x : X) : F (q x) = q (S x) :=
    Subtype.ext ((both (rep (q x)) x).mpr (congrArg Subtype.val (sec (q x))))
  have inj : Injective F := by
    intro i j he
    obtain ⟨x, rfl⟩ := sur i
    obtain ⟨y, rfl⟩ := sur j
    rw [eq, eq] at he
    exact Subtype.ext ((both x y).mp (congrArg Subtype.val he))
  have ontoF : Surjective F := by
    intro i
    obtain ⟨y, rfl⟩ := sur i
    obtain ⟨x, rfl⟩ := onto hp hs recurs y
    exact ⟨q x, eq x⟩
  let σ := Equiv.ofBijective F ⟨inj, ontoF⟩
  have no (i) : σ i ≠ i := by
    obtain ⟨x, rfl⟩ := sur i
    intro fix
    exact moves x (congrArg Subtype.val ((eq x).symm.trans fix))
  have semi : Semiconj q S σ := fun x => (eq x).symm
  have periodic (i) : ∃ k : ℕ, σ^[p^k] i = i := by
    obtain ⟨x, rfl⟩ := sur i
    obtain ⟨k, hk⟩ := (returns recurs cq x).exists
    exact ⟨k, ((semi.iterate_right (p^k)) x).symm.trans hk⟩
  let w := fun i => μ (q ⁻¹' {i})
  have fixed (i) : w (σ i) = w i := by
    have cl : IsClopen (q ⁻¹' {σ i}) :=
      ⟨(isClosed_discrete _).preimage cq, (isOpen_discrete _).preimage cq⟩
    have e : S ⁻¹' (q ⁻¹' {σ i}) = q ⁻¹' {i} := by
      ext x
      change q (S x) = σ i ↔ q x = i
      rw [semi x, σ.injective.eq_iff]
    exact (inv _ cl).symm.trans (congrArg μ e)
  have mass : (∑ i, w i) = 1 := (partition q cq μ zero add).trans one
  have div := finiteMass p hp J σ no periodic w fixed
  rw [mass] at div
  exact hp.not_dvd_one (by exact_mod_cast div)


theorem main : H1 → H2 →
    OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2.H1 := by
  intro degree finiteMass n hn p hp c r hr f T hf ht inj move eq recurs y hy disc
  let K := {x ∈ closedBall c r | f x = y}
  have closed : IsClosed K :=
    hf.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := y))
  have compact : IsCompact K := (isCompact_closedBall c r).of_isClosed_subset closed
    (fun _ h => h.1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr disc
  have small (x : K) : x.val ∈ ball c (r/2) := by
    have d := (move x.val x.property.1).1
    rw [x.property.2, dist_comm] at d
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle x.val y c]
  have into (x : K) : T x.val ∈ K := by
    refine ⟨?_, (eq x.val (small x)).trans x.property.2⟩
    have h := mem_ball.mp (small x)
    have d := (move x.val x.property.1).2
    apply mem_closedBall.mpr
    linarith [dist_triangle (T x.val) x.val c]
  let S : K → K := fun x => ⟨T x.val, into x⟩
  have cont : Continuous S :=
    (continuousOn_iff_continuous_domRestrict.mp (ht.mono (show K ⊆ closedBall c r from
      fun _ h => h.1))).subtype_mk _
  have semi : Semiconj (fun x : K => x.val) S T := fun _ => rfl
  have ret (x : K) : Tendsto (fun k : ℕ => S^[p^k] x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have h : (fun k : ℕ => (S^[p^k] x).val) = (fun k : ℕ => T^[p^k] x.val) :=
      funext (fun k => (semi.iterate_right (p^k)) x)
    rw [h]
    exact recurs x.val (small x)
  obtain ⟨μ, zero, one, add, inv⟩ :=
    degree n hn c r hr f T hf ht inj move eq y hy disc S (fun _ => rfl) (onto hp cont ret)
  obtain ⟨x, hx⟩ := obstruction finiteMass hp cont ret μ zero one add inv
  exact ⟨x.val, x.property.1, x.property.2, congrArg Subtype.val hx⟩

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H1_R1
