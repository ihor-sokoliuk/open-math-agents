import OMAReductions.R_mo_296422_R1

-- Credit: @ihor-sokoliuk
/-!
# A finite prefix test for two-generator Tarski monster presentations

The target and the prime-cardinality argument follow
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-296422.R1.lean
A related cyclic-or-generating pair criterion occurs in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.lean

Here one sequence of relators suffices. A test sees finitely many words,
finitely many markers and a finite prefix of that sequence. No stage is
required to satisfy the exponent law globally.
-/

namespace OMA.R_mo_296422_R1_H2_R1

open Filter

/-- Transfer in both directions for a surjection with an increasing
exhaustion of its kernel. The stages need not be normal. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ) (f : FreeGroup Bool →* G)
    (N : ℕ → Subgroup (FreeGroup Bool)), p.Prime → Function.Surjective f →
    Monotone N → (⨆ n, N n) = f.ker →
    ((Infinite G ∧ (∀ x : G, x ^ p = 1) ∧
      ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = p) ↔
    ∃ w : ℕ → FreeGroup Bool, ∀ (S : Finset (FreeGroup Bool)) (m : ℕ),
      ∃ n ≥ m, (∀ i ≤ m, ∀ j ≤ m, i ≠ j → w i / w j ∉ N n) ∧
        ∀ u ∈ S, u ^ p ∈ N n ∧ ∀ v ∈ S,
          u ∈ N n ∨ (∃ k : ℤ, u ^ k / v ∈ N n) ∨
            ∀ b : Bool, ∃ a ∈ Subgroup.closure ({u,v} : Set (FreeGroup Bool)),
              a / FreeGroup.of b ∈ N n)

/-- One prime and one stream of relators. For any finite batch and any
marker cutoff, a sufficiently long prefix must pass the tests together. -/
def H2 : Prop :=
  ∃ (p : ℕ) (r : ℕ → FreeGroup Bool), p.Prime ∧
    let N := fun n : ℕ => Subgroup.normalClosure (r '' Set.Iic n)
    ∃ w : ℕ → FreeGroup Bool, ∀ (S : Finset (FreeGroup Bool)) (m : ℕ),
      ∃ n ≥ m, (∀ i ≤ m, ∀ j ≤ m, i ≠ j → w i / w j ∉ N n) ∧
        ∀ u ∈ S, u ^ p ∈ N n ∧ ∀ v ∈ S,
          u ∈ N n ∨ (∃ k : ℤ, u ^ k / v ∈ N n) ∨
            ∀ b : Bool, ∃ a ∈ Subgroup.closure ({u,v} : Set (FreeGroup Bool)),
              a / FreeGroup.of b ∈ N n

/-- In a proper subgroup of prime cardinality, any nonidentity
element generates every other element. -/
theorem pair_cases {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = p) (x y : G) :
    x = 1 ∨ y ∈ Subgroup.zpowers x ∨ Subgroup.closure ({x,y} : Set G) = ⊤ := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 1
  · exact Or.inl hx
  let K := Subgroup.closure ({x,y} : Set G)
  by_cases ht : K = ⊤
  · exact Or.inr (Or.inr ht)
  have h₁ : x ∈ K := Subgroup.subset_closure (by simp)
  have h₂ : y ∈ K := Subgroup.subset_closure (by simp)
  have hb : K ≠ ⊥ := by
    intro he
    exact hx (by simpa [he] using h₁)
  have hn : (⟨x,h₁⟩ : K) ≠ 1 := fun he => hx (congrArg Subtype.val he)
  obtain ⟨k,hk⟩ := mem_zpowers_of_prime_card (h K ht hb) (g' := (⟨y,h₂⟩ : K)) hn
  exact Or.inr (Or.inl ⟨k, congrArg Subtype.val hk⟩)

/-- A Tarski group admits a marking by two generators. -/
theorem marking {G : Type} [Group G] [Infinite G] {p : ℕ} (hp : p.Prime)
    (exp : ∀ x : G, x ^ p = 1)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = p) :
    ∃ f : FreeGroup Bool →* G, Function.Surjective f := by
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  have finite := (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,exp x⟩).finite_zpowers
  obtain ⟨y,hy⟩ := finite.exists_notMem
  have top := ((pair_cases hp h x y).resolve_left hx).resolve_left hy
  let g : Bool → G := fun b => if b then x else y
  refine ⟨FreeGroup.lift g, ?_⟩
  rw [FreeGroup.lift_surjective_iff_closure_range_eq_top]
  apply top_unique
  rw [← top]
  exact Subgroup.closure_mono (Set.pair_subset_iff.mpr ⟨⟨true,rfl⟩,⟨false,rfl⟩⟩)

theorem image_pair {G : Type} [Group G] (f : FreeGroup Bool →* G) (u v : FreeGroup Bool) :
    (Subgroup.closure ({u,v} : Set (FreeGroup Bool))).map f =
      Subgroup.closure ({f u, f v} : Set G) := by
  rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]

/-- It suffices to express the two marked generators as words in the pair. -/
theorem generated_iff {G : Type} [Group G] (f : FreeGroup Bool →* G)
    (surj : Function.Surjective f) (u v : FreeGroup Bool) :
    Subgroup.closure ({f u, f v} : Set G) = ⊤ ↔
    ∀ b : Bool, ∃ a ∈ Subgroup.closure ({u,v} : Set (FreeGroup Bool)),
      a / FreeGroup.of b ∈ f.ker := by
  simp only [MonoidHom.div_mem_ker_iff, ← Subgroup.mem_map, image_pair]
  constructor
  · intro h b
    simp [h]
  intro h
  apply top_unique
  have cover : (Subgroup.closure (Set.range (FreeGroup.of : Bool → FreeGroup Bool))).map f = ⊤ := by
    rw [FreeGroup.closure_range_of, Subgroup.map_top_of_surjective f surj]
  rw [← cover, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  exact h b

/-- Every kernel element is present from a finite stage onwards. -/
theorem present {G : Type} [Group G] {f : FreeGroup Bool →* G}
    {N : ℕ → Subgroup (FreeGroup Bool)}
    (mono : Monotone N) (lim : (⨆ n, N n) = f.ker)
    {a : FreeGroup Bool} (h : a ∈ f.ker) : ∀ᶠ n in atTop, a ∈ N n := by
  rw [← lim, Subgroup.mem_iSup_of_directed mono.directed_le] at h
  obtain ⟨i,hi⟩ := h
  exact (eventually_ge_atTop i).mono fun _ hn => mono hn hi

/-- Every normal kernel on the two-generator free group is exhausted by
the normal closures of prefixes of a single sequence of relators. -/
theorem relators (K : Subgroup (FreeGroup Bool)) [K.Normal] :
    ∃ r : ℕ → FreeGroup Bool, (⨆ n : ℕ, Subgroup.normalClosure (r '' Set.Iic n)) = K := by
  obtain ⟨g,hg⟩ := exists_surjective_nat K
  let r := fun i => (g i : FreeGroup Bool)
  refine ⟨r, le_antisymm (iSup_le fun i => Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ ⟨j,_,rfl⟩
    exact (g j).property
  intro a ha
  obtain ⟨i,hi⟩ := hg ⟨a,ha⟩
  apply le_iSup (fun n : ℕ => Subgroup.normalClosure (r '' Set.Iic n)) i
  apply Subgroup.subset_normalClosure
  exact ⟨i, Set.mem_Iic.mpr le_rfl, congrArg Subtype.val hi⟩

theorem nested (r : ℕ → FreeGroup Bool) :
    Monotone (fun n : ℕ => Subgroup.normalClosure (r '' Set.Iic n)) :=
  fun _ _ h => Subgroup.normalClosure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem criterion (bridge : H1) : OMA.R_mo_296422_R1.H2 ↔ H2 := by
  constructor
  · rintro ⟨p,G,inst,hp,hi,exp,h⟩
    let : Infinite G := hi
    obtain ⟨f,surj⟩ := marking hp exp h
    obtain ⟨r,hr⟩ := relators f.ker
    exact ⟨p,r,hp,(bridge G p f _ hp surj (nested r) hr).mp ⟨hi,exp,h⟩⟩
  · rintro ⟨p,r,hp,h⟩
    let N := fun n : ℕ => Subgroup.normalClosure (r '' Set.Iic n)
    let K := ⨆ n, N n
    let : K.Normal := by unfold K N; infer_instance
    refine ⟨p,FreeGroup Bool ⧸ K,inferInstance,hp,?_⟩
    exact (bridge _ p (QuotientGroup.mk' K) N hp (QuotientGroup.mk'_surjective K)
      (nested r) (QuotientGroup.ker_mk' K).symm).mpr h

theorem main : H1 → H2 → OMA.R_mo_296422_R1.H2 :=
  fun bridge presentation => (criterion bridge).mpr presentation

end OMA.R_mo_296422_R1_H2_R1
