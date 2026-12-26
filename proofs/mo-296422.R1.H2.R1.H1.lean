import OMAReductions.R_mo_296422_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Kernel exhaustions and prime-order proper subgroups

The ordered-pair argument is related to the cyclic-or-generating criterion of
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.lean
For ordered pairs one may take the first element itself as cyclic generator
unless it is trivial.
-/

open Filter OMA.R_mo_296422_R1_H2_R1

theorem OMA.solution : OMA.R_mo_296422_R1_H2_R1.H1 := by
  intro G inst p f N hp surj mono lim
  let : Fact p.Prime := ⟨hp⟩
  have sub (n : ℕ) : N n ≤ f.ker := lim ▸ le_iSup N n
  constructor
  · rintro ⟨hi,exp,hcard⟩
    let : Infinite G := hi
    let e := Infinite.natEmbedding G
    choose w hw using fun i : ℕ => surj (e i)
    refine ⟨w, ?_⟩
    intro S m
    have ev : ∀ᶠ n in atTop, ∀ u ∈ S, u ^ p ∈ N n ∧ ∀ v ∈ S,
          u ∈ N n ∨ (∃ k : ℤ, u ^ k / v ∈ N n) ∨
            ∀ b : Bool, ∃ a ∈ Subgroup.closure ({u,v} : Set (FreeGroup Bool)),
              a / FreeGroup.of b ∈ N n := by
      apply (eventually_all_finset S).mpr
      intro u _
      apply Filter.Eventually.and
      · apply present mono lim
        rw [MonoidHom.mem_ker, map_pow, exp]
      apply (eventually_all_finset S).mpr
      intro v _
      rcases pair_cases hp hcard (f u) (f v) with hu | ⟨k,hk⟩ | ht
      · exact (present mono lim (MonoidHom.mem_ker.mpr hu)).mono fun _ h => Or.inl h
      · have h : u ^ k / v ∈ f.ker := by
          rw [MonoidHom.div_mem_ker_iff, map_zpow]
          exact hk
        exact (present mono lim h).mono fun _ hv => Or.inr (Or.inl ⟨k,hv⟩)
      · have gen := (generated_iff f surj u v).mp ht
        refine Filter.Eventually.mono ?_ (fun _ h => Or.inr (Or.inr h))
        apply eventually_all.mpr
        intro b
        obtain ⟨a,ha,hr⟩ := gen b
        exact (present mono lim hr).mono fun _ h => ⟨a,ha,h⟩
    obtain ⟨n,hn,tests⟩ := ((eventually_ge_atTop m).and ev).exists
    refine ⟨n,hn,?_,tests⟩
    intro i _ j _ hij h
    have he := f.div_mem_ker_iff.mp (sub n h)
    rw [hw,hw] at he
    exact hij (e.injective he)
  rintro ⟨w,tests⟩
  have inject : Function.Injective (fun i => f (w i)) := by
    intro i j h
    by_contra hij
    have hk : w i / w j ∈ f.ker := f.div_mem_ker_iff.mpr h
    obtain ⟨m,hm⟩ := eventually_atTop.mp (present mono lim hk)
    obtain ⟨n,hn,separate,_⟩ := tests ∅ (max m (max i j))
    exact separate i (by omega) j (by omega) hij (hm n (by omega))
  have exp (x : G) : x ^ p = 1 := by
    obtain ⟨u,rfl⟩ := surj x
    obtain ⟨n,_,_,batch⟩ := tests {u} 0
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (sub n (batch u (by simp)).1)
  refine ⟨Infinite.of_injective _ inject,exp,?_⟩
  intro H ht hb
  obtain ⟨x,hx,hne⟩ := H.bot_or_exists_ne_one.resolve_left hb
  obtain ⟨u,rfl⟩ := surj x
  have eq : H = Subgroup.zpowers (f u) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hx)
    intro y hy
    obtain ⟨v,rfl⟩ := surj y
    obtain ⟨n,_,_,batch⟩ := tests {u,v} 0
    rcases (batch u (by simp)).2 v (by simp) with hu | ⟨k,hk⟩ | gen
    · exact (hne (MonoidHom.mem_ker.mp (sub n hu))).elim
    · exact ⟨k, (map_zpow f u k).symm.trans (f.div_mem_ker_iff.mp (sub n hk))⟩
    · have top := (generated_iff f surj u v).mpr (fun b => by
        obtain ⟨a,ha,hr⟩ := gen b
        exact ⟨a,ha,sub n hr⟩)
      have le : Subgroup.closure ({f u,f v} : Set G) ≤ H := by
        rw [Subgroup.closure_le]
        exact Set.pair_subset_iff.mpr ⟨hx,hy⟩
      rw [top] at le
      exact (ht (top_unique le)).elim
  rw [eq, Nat.card_zpowers]
  exact orderOf_eq_prime (exp _) hne
