import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R2

/-!
# Perfect matchings and integer dependencies for AME(8,4)

This formalizes the parity observation of the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean
and shows that arbitrary matching permutations can be replaced by involutions.
-/

-- Credit: @ihor-sokoliuk

open OpenQuantumProblem35

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1

/-- Prescribing the value one on a family in an additive group is consistent
on some subgroup precisely when every integer dependency has even total. -/
def H1 : Prop :=
  ∀ (A I : Type) [AddCommGroup A] (r : I → A),
    (∃ (L : AddSubgroup A) (g : L →+ ZMod 2),
      ∀ i, ∃ h : r i ∈ L, g ⟨_, h⟩ = 1) ↔
    ∀ c : I →₀ ℤ, c.sum (fun i z => z • r i) = 0 → Even (c.sum fun _ z => z)

/-- The finite support and pairings remain to be found. A pairing fixes
exactly the unshared columns. Dependencies are tested jointly across all cuts. -/
def H2 : Prop :=
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  ∃ (C : Finset (Config 8 4)) (k : ℕ), 0 < k ∧ C.card = 256*k ∧
    (∀ π a, (Finset.univ.filter (fun b => atCut π a b ∈ C)).card = k) ∧
    ∃ σ : ∀ (_ : Equiv.Perm (Fin 8)) (a a' : Config 4 4), a ≠ a' → Equiv.Perm (Config 4 4),
      let P := fun π a a' b => atCut π a b ∈ C ∧ atCut π a' b ∈ C
      let d := fun π a a' b => e (atCut π a b) - e (atCut π a' b)
      (∀ π a a' h, Function.Involutive (σ π a a' h) ∧
        ∀ b, σ π a a' h b = b ↔ ¬ P π a a' b) ∧
      let R := {v : Config 8 4 →₀ ℤ | ∃ π a a' h b,
        P π a a' b ∧ v = d π a a' b - d π a a' (σ π a a' h b)}
      ∀ c : R →₀ ℤ, c.sum (fun i z => z • i.val) = 0 → Even (c.sum fun _ z => z)

/-- Choose a separate origin in each coset. No extension of the character
to a homomorphism on the whole ambient group is required. -/
lemma coset_colour {A : Type} [AddCommGroup A] (L : AddSubgroup A) (g : L →+ ZMod 2) :
    ∃ c : A → ZMod 2, ∀ x y (h : x - y ∈ L), c x - c y = g ⟨_, h⟩ := by
  let o := fun x : A => (x : A ⧸ L).out
  have ho (x : A) : x - o x ∈ L :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq' (x : A ⧸ L)).symm
  let v := fun x : A => (⟨x - o x, ho x⟩ : L)
  refine ⟨fun x => g (v x), ?_⟩
  intro x y h
  have same : o x = o y := congrArg Quotient.out (QuotientAddGroup.eq_iff_sub_mem.mpr h)
  rw [← map_sub]
  apply congrArg g
  apply Subtype.ext
  change x - o x - (y - o y) = x - y
  rw [same]
  abel

/-- Every return of a shared column has even length. -/
lemma even_return {B : Type} (σ : Equiv.Perm B) (P : B → Prop) (c : B → ZMod 2)
    (pres : ∀ x, P x ↔ P (σ x)) (flip : ∀ x, P x → c x - c (σ x) = 1)
    (x : B) (hx : P x) (n : ℕ) (hn : σ^[n] x = x) : Even n := by
  have step (m : ℕ) : P (σ^[m] x) ∧ c x - c (σ^[m] x) = (m : ZMod 2) := by
    induction m with
    | zero => simp [hx]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(pres _).mp ih.1, ?_⟩
      rw [Nat.cast_succ, ← ih.2, ← flip _ ih.1]
      abel
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← (step n).2, hn, sub_self]

/-- Alternate the forward and backward edges according to the two colours.
This keeps only disjoint transpositions on the prescribed subset. -/
lemma make_pairs {B : Type} (σ : Equiv.Perm B) (P : B → Prop) (c : B → ZMod 2)
    (pres : ∀ x, P x ↔ P (σ x)) (flip : ∀ x, P x → c x - c (σ x) = 1) :
    ∃ τ : Equiv.Perm B, Function.Involutive τ ∧
      (∀ x, τ x = x ↔ ¬ P x) ∧
      ∀ x, P x → τ x = σ x ∨ σ (τ x) = x := by
  classical
  have back (x) (h : P x) : P (σ.symm x) :=
    (pres _).mpr (by simpa)
  have rev (x) (h : P x) : c (σ.symm x) - c x = 1 := by
    simpa using flip (σ.symm x) (back x h)
  have flip' : ∀ a b : ZMod 2, a - b = 1 → (a = 0 ↔ b ≠ 0) := by decide
  let f := fun x => if P x then (if c x = 0 then σ x else σ.symm x) else x
  have inv : Function.Involutive f := by
    intro x
    by_cases hx : P x
    · by_cases hc : c x = 0
      · have hn := (flip' _ _ (flip x hx)).mp hc
        simp [f, hx, hc, (pres x).mp hx, hn]
      · have hz := (flip' _ _ (rev x hx)).mpr hc
        simp [f, hx, hc, back x hx, hz]
    · simp [f, hx]
  refine ⟨inv.toPerm f, inv, ?_, ?_⟩
  · intro x
    change f x = x ↔ ¬ P x
    constructor
    · intro he hx
      have hs : σ x = x := by
        by_cases hc : c x = 0
        · simpa [f, hx, hc] using he
        · have hh : σ.symm x = x := by simpa [f, hx, hc] using he
          exact (congrArg σ hh).symm.trans (σ.apply_symm_apply x)
      have := flip x hx
      simp [hs] at this
    · intro hx
      simp [f, hx]
  · intro x hx
    change f x = σ x ∨ σ (f x) = x
    by_cases hc : c x = 0 <;> simp [f, hx, hc]

/-- Reversing a rectangle negates its vector and keeps its odd parity. -/
lemma pair_edges {A B : Type} [AddCommGroup A] (L : AddSubgroup A) (g : L →+ ZMod 2)
    (d : B → A) (P : B → Prop) (σ : Equiv.Perm B)
    (pres : ∀ x, P x ↔ P (σ x))
    (odd : ∀ x, P x → ∃ h : d x - d (σ x) ∈ L, g ⟨_, h⟩ = 1) :
    ∃ τ : Equiv.Perm B, (Function.Involutive τ ∧ ∀ x, τ x = x ↔ ¬ P x) ∧
      ∀ x, P x → ∃ h : d x - d (τ x) ∈ L, g ⟨_, h⟩ = 1 := by
  obtain ⟨c, hc⟩ := coset_colour L g
  have flip (x) (hx : P x) : c (d x) - c (d (σ x)) = 1 := by
    obtain ⟨h, he⟩ := odd x hx
    exact (hc _ _ h).trans he
  obtain ⟨τ, inv, fixed, edge⟩ := make_pairs σ P (fun x => c (d x)) pres flip
  refine ⟨τ, ⟨inv, fixed⟩, ?_⟩
  intro x hx
  rcases edge x hx with hf | hr
  · rw [hf]
    exact odd x hx
  · have ht : P (τ x) := (pres _).mpr (by rw [hr]; exact hx)
    have h := odd (τ x) ht
    rw [hr] at h
    obtain ⟨hm, he⟩ := h
    have hm' : d x - d (τ x) ∈ L := by simpa using L.neg_mem hm
    refine ⟨hm', ?_⟩
    have hneg : (⟨d x - d (τ x), hm'⟩ : L) = -⟨d (τ x) - d x, hm⟩ := by
      apply Subtype.ext
      exact (neg_sub _ _).symm
    rw [hneg, map_neg, he]
    decide

private lemma rect_sub {A : Type} [AddCommGroup A] (x y u v : A) :
    x - y - (u - v) = x - y - u + v := by abel

/-- In particular the perfect matching restriction loses no parent solutions.
All cuts keep the same support and the same parity character. -/
theorem normalize (parity : H1) : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H1 → H2 := by
  classical
  rintro ⟨C, k, hk, hC, hrows, L, g, hmatch⟩
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  let P := fun π a a' b => atCut π a b ∈ C ∧ atCut π a' b ∈ C
  let d := fun π a a' b => e (atCut π a b) - e (atCut π a' b)
  have pairs (π : Equiv.Perm (Fin 8)) (a a' : Config 4 4) (h : a ≠ a') :
      ∃ τ : Equiv.Perm (Config 4 4),
        (Function.Involutive τ ∧ ∀ b, τ b = b ↔ ¬ P π a a' b) ∧
        ∀ b, P π a a' b → ∃ h : d π a a' b - d π a a' (τ b) ∈ L, g ⟨_, h⟩ = 1 := by
    obtain ⟨σ, hσ⟩ := hmatch π a a' h
    apply pair_edges L g (d π a a') (P π a a') σ (fun b => (hσ b).1)
    intro b hb
    unfold d
    rw [rect_sub]
    exact (hσ b).2 hb.1 hb.2
  choose σ hσ using pairs
  refine ⟨C, k, hk, hC, hrows, σ, fun π a a' h => (hσ π a a' h).1, ?_⟩
  let R := {v : Config 8 4 →₀ ℤ | ∃ π a a' h b,
    P π a a' b ∧ v = d π a a' b - d π a a' (σ π a a' h b)}
  apply (parity _ R (fun i => i.val)).mp
  refine ⟨L, g, ?_⟩
  rintro ⟨v, π, a, a', h, b, hb, rfl⟩
  exact (hσ π a a' h).2 b hb

/-- A necessary test on the support alone. Every pair of distinct rows shares
an even number of occupied columns in each balanced cut. -/
theorem support_obstruction (parent : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H1) :
    let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
      permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
    ∃ (C : Finset (Config 8 4)) (k : ℕ), 0 < k ∧ C.card = 256*k ∧
      (∀ π a, (Finset.univ.filter (fun b => atCut π a b ∈ C)).card = k) ∧
      ∀ π a a', a ≠ a' → Even (Finset.univ.filter
        (fun b => atCut π a b ∈ C ∧ atCut π a' b ∈ C)).card := by
  obtain ⟨C, k, hk, hC, hrows, L, g, hmatch⟩ := parent
  refine ⟨C, k, hk, hC, hrows, ?_⟩
  intro π a a' ha
  obtain ⟨σ, hσ⟩ := hmatch π a a' ha
  obtain ⟨c, hc⟩ := coset_colour L g
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let cut := fun a b : Config 4 4 =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  let d := fun b => e (cut a b) - e (cut a' b)
  let P := fun b => cut a b ∈ C ∧ cut a' b ∈ C
  let w := fun b => if P b then c (d b) else 0
  have diff (b) : (if P b then (1 : ZMod 2) else 0) = w b - w (σ b) := by
    have pres : P b ↔ P (σ b) := (hσ b).1
    by_cases hb : P b
    · have rel : ∃ h : d b - d (σ b) ∈ L, g ⟨_, h⟩ = 1 := by
        unfold d
        rw [rect_sub]
        exact (hσ b).2 hb.1 hb.2
      obtain ⟨hm, he⟩ := rel
      simp only [w, if_pos hb, if_pos (pres.mp hb)]
      exact ((hc _ _ hm).trans he).symm
    · simp [w, hb, mt pres.mpr hb]
  apply ZMod.natCast_eq_zero_iff_even.mp
  change ((Finset.univ.filter P).card : ZMod 2) = 0
  calc
    _ = ∑ b, if P b then (1 : ZMod 2) else 0 := by rw [← Finset.sum_filter]; simp
    _ = ∑ b, (w b - w (σ b)) := Finset.sum_congr rfl fun b _ => diff b
    _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp σ w, sub_self]

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H1 := by
  rintro parity ⟨C, k, hk, hC, hrows, σ, hpairs, hdep⟩
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  let P := fun π a a' b => atCut π a b ∈ C ∧ atCut π a' b ∈ C
  let d := fun π a a' b => e (atCut π a b) - e (atCut π a' b)
  let R := {v : Config 8 4 →₀ ℤ | ∃ π a a' h b,
    P π a a' b ∧ v = d π a a' b - d π a a' (σ π a a' h b)}
  obtain ⟨L, g, hg⟩ := (parity _ R (fun i => i.val)).mpr hdep
  refine ⟨C, k, hk, hC, hrows, L, g, ?_⟩
  intro π a a' h
  let τ := σ π a a' h
  obtain ⟨inv, fixed⟩ := hpairs π a a' h
  have pres (b) (hb : P π a a' b) : P π a a' (τ b) := by
    by_contra hn
    have he := (fixed (τ b)).mpr hn
    rw [show σ π a a' h (τ b) = b from inv b] at he
    exact (fixed b).mp he.symm hb
  refine ⟨τ, ?_⟩
  intro b
  constructor
  · exact ⟨pres b, fun hb => by simpa only [show τ (τ b) = b from inv b] using pres (τ b) hb⟩
  · intro hx hy
    have hr := hg ⟨d π a a' b - d π a a' (τ b), π, a, a', h, b, ⟨hx, hy⟩, rfl⟩
    change ∃ hm : d π a a' b - d π a a' (τ b) ∈ L, g ⟨_, hm⟩ = 1 at hr
    unfold d at hr
    rw [rect_sub] at hr
    exact hr

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1
