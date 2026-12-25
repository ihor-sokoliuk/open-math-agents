import OMAReductions.R_mo_60011_R1_H2_R2

/-!
# Compactness for finite Cayley trees

Normalize every root by left translation. Each edge step then lies in
one fixed finite set. An ultrafilter extending the depth tails chooses
a step on every edge. For any two words, the two stabilizations can be
tested at a common depth, even when the lengths differ.
-/
-- Credit: @ihor-sokoliuk

open Filter

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R2.H2 := by
  classical
  intro G _ K finite
  choose g inj edge using finite
  let f (n : ℕ) (w : List Bool) := (g n [])⁻¹ * g n w
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have deep (k : ℕ) : ∀ᶠ n in U, k ≤ n :=
    (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le atTop)
  let S : Set G := (K : Set G) ∪ (fun x : G => x⁻¹) '' (K : Set G)
  have fin : S.Finite := K.finite_toSet.union (K.finite_toSet.image _)
  have label (b : Bool) (w : List Bool) :
      ∃ s ∈ S, ∀ᶠ n in U, f n (b :: w) = f n w * s := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun s n => f n (b :: w) = f n w * s) fin).mp
    filter_upwards [deep (w.length+1)] with n hn
    obtain ⟨s,hs,e⟩ := edge n b w hn
    refine ⟨s,?_,?_⟩
    · rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr ⟨s⁻¹,h,inv_inv s⟩
    · dsimp only [f]
      rw [e,mul_assoc]
  have stable (w : List Bool) : ∃ x, ∀ᶠ n in U, f n w = x := by
    induction w with
    | nil => exact ⟨1, Eventually.of_forall (fun n => inv_mul_cancel _)⟩
    | cons b w ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨s,_,hs⟩ := label b w
      refine ⟨x*s,?_⟩
      filter_upwards [hx,hs] with n h e
      rw [e,h]
  choose φ limit using stable
  refine ⟨φ,?_,?_⟩
  · intro u v eq
    obtain ⟨n,hu,hv,h1,h2⟩ :=
      ((deep u.length).and ((deep v.length).and ((limit u).and (limit v)))).exists
    exact inj n u v hu hv (mul_left_cancel (h1.trans (eq.trans h2.symm)))
  · intro b w
    obtain ⟨s,hs,he⟩ := label b w
    refine ⟨s,?_,?_⟩
    · rcases hs with h | ⟨z,h,rfl⟩
      · exact Or.inl h
      · exact Or.inr (by simpa using h)
    · obtain ⟨n,h1,h2,h3⟩ := ((limit (b :: w)).and ((limit w).and he)).exists
      rw [← h1,← h2,h3]

