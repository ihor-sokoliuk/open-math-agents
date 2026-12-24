import OMAReductions.R_opg_5_local_tensions_R1_H1_R1

/-!
# Integral periods and vertex potentials

Select the same root throughout each connected component. A pair
of walks with a common start can be joined by reversing the first,
subtracting its real height. Comparing the two routes from the source
of an edge to the root gives its corrected integer value.
-/
-- Credit: @ihor-sokoliuk

open OMA.S_opg_5_local_tensions

theorem OMA.solution : OMA.R_opg_5_local_tensions_R1_H1_R1.H2 := by
  classical
  intro V E src dst w I hn hs hp
  have join {a b : V} (p : Walk src dst a b) :
      ∀ c (q : Walk src dst a c), ∃ r : Walk src dst b c, I _ _ r = I _ _ q - I _ _ p := by
    induction p with
    | nil a =>
      intro c q
      exact ⟨q, by rw [hn, sub_zero]⟩
    | step e rev t ih =>
      intro c q
      cases rev
      · obtain ⟨r, hr⟩ := ih c (.step e true q)
        refine ⟨r, ?_⟩
        rw [hr, hs]
        erw [hs e true c q]
        simp only [Bool.false_eq_true, if_false, if_true]
        ring!
      · obtain ⟨r, hr⟩ := ih c (.step e false q)
        refine ⟨r, ?_⟩
        rw [hr, hs]
        erw [hs e false c q]
        simp only [Bool.false_eq_true, if_false, if_true]
        ring!
  let reach : V → Set V := fun a => {b | Nonempty (Walk src dst a b)}
  have nonempty (a : V) : (reach a).Nonempty := ⟨a, ⟨.nil a⟩⟩
  let pick : {s : Set V // s.Nonempty} → V := fun s => s.property.some
  let root := fun a => pick ⟨reach a, nonempty a⟩
  have root_eq (e : E) : root (src e) = root (dst e) := by
    apply congrArg pick
    apply Subtype.ext
    change reach (src e) = reach (dst e)
    ext b
    constructor
    · rintro ⟨p⟩
      exact ⟨.step e true p⟩
    · rintro ⟨p⟩
      exact ⟨.step e false p⟩
  have toRoot (a : V) : Nonempty (Walk src dst a (root a)) := (nonempty a).some_mem
  have potential (a : V) : ∃ t : ℝ, ∃ p : Walk src dst a (root a), I _ _ p = t := by
    obtain ⟨p⟩ := toRoot a
    exact ⟨_, p, rfl⟩
  choose T hT using potential
  let f := fun a => Int.fract (T a)
  have integral (e : E) : ∃ z : ℤ, (z : ℝ) = w e + f (dst e) - f (src e) := by
    have h := hT (src e)
    rw [root_eq e] at h
    obtain ⟨p, he⟩ := h
    obtain ⟨q, hq⟩ := hT (dst e)
    obtain ⟨r, hr⟩ := join p (root (dst e)) (.step e false q)
    obtain ⟨k, hk⟩ := hp _ r
    erw [hr, hs e false _ q, hq, he] at hk
    refine ⟨k - ⌊T (dst e)⌋ + ⌊T (src e)⌋, ?_⟩
    simp only [Bool.false_eq_true, if_false] at hk
    dsimp only [f, Int.fract]
    push_cast
    rw [← hk]
    ring
  choose z hz using integral
  refine ⟨z, f, fun a => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hz, ?_⟩
  intro a b p
  induction p with
  | nil a => simp [Walk.height, hn]
  | step e rev t ih =>
    rw [Walk.height, hs, Int.cast_add, ih]
    cases rev <;> simp [startVertex, endVertex, hz] <;> ring

