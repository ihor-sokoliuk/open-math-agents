import OMAReductions.R_oeis_a214495_R1_H2_R1

-- Credit: @ihor-sokoliuk

open Finset

private theorem count_two (p A : ℕ) [Fact p.Prime] (hp : 2 < p) (ha : ¬ p ∣ A) :
    (univ.filter fun x : ZMod p => (x+1)*A = 1 ∨ (x+1)*A = -1).card = 2 := by
  have hn : (A : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff A p).mp ha
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬ p ∣ 2 from fun hd => hp.not_ge (Nat.le_of_dvd (by decide) hd))
    simpa using h
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    apply htwo
    linear_combination h
  have hc : ({1,-1} : Finset (ZMod p)).card = 2 := by simp [hne]
  rw [← hc]
  refine card_bij (fun x _ => (x+1)*A) ?_ ?_ ?_
  · intro x hx
    simpa only [mem_insert,mem_singleton] using (mem_filter.mp hx).2
  · intro x _ y _ h
    exact add_right_cancel (mul_right_cancel₀ hn h)
  · intro y hy
    have he : (y / A - 1 + 1) * A = y := by rw [sub_add_cancel,div_mul_cancel₀ _ hn]
    exact ⟨y / A - 1,mem_filter.mpr ⟨mem_univ _,by simpa only [he,mem_insert,mem_singleton] using hy⟩,he⟩

/-- Over a complete period the Chinese remainder equivalence turns joint
forbidden residues into a product of independent two-element sets. -/
theorem OMA.solution : OMA.R_oeis_a214495_R1_H2_R1.H1 := by
  intro A J h
  let a := fun p : J => p.val
  have hc : Pairwise (fun i j => (a i).Coprime (a j)) := by
    intro i j hne
    exact (Nat.coprime_primes (h _ i.property).1 (h _ j.property).1).mpr
      (fun he => hne (Subtype.ext he))
  have hd : (∏ p : J, a p) = ∏ p ∈ J, p := prod_attach J (fun p => p)
  let d := ∏ p : J, a p
  have : NeZero d := ⟨(prod_pos (fun p _ => (h _ p.property).1.pos) : 0 < d).ne'⟩
  have : ∀ p : J, Fact (a p).Prime := fun p => ⟨(h _ p.property).1⟩
  let B := fun p : J => univ.filter fun x : ZMod (a p) => (x+1)*A = 1 ∨ (x+1)*A = -1
  let e := ZMod.prodEquivPi a hc
  have hcast (i : ℕ) (p : J) : e (i : ZMod d) p = (i : ZMod (a p)) := by
    rw [map_natCast]
    rfl
  have hB (i : ℕ) : e (i : ZMod d) ∈ Fintype.piFinset B ↔
      ∀ p ∈ J, ((i : ZMod p)+1)*A = 1 ∨ ((i : ZMod p)+1)*A = -1 := by
    simp only [Fintype.mem_piFinset, B, mem_filter, mem_univ, true_and, hcast]
    exact ⟨fun hi p hp => hi ⟨p,hp⟩,fun hi p => hi _ p.property⟩
  have hcard : (Fintype.piFinset B).card = 2 ^ J.card := by
    rw [Fintype.card_piFinset]
    have hc' (p : J) : (B p).card = 2 :=
      count_two _ A (h _ p.property).2.1 (h _ p.property).2.2
    simp [hc']
  rw [← hd,← hcard]
  refine card_bij (fun i _ => e (i : ZMod d)) ?_ ?_ ?_
  · exact fun i hi => (hB i).mpr (mem_filter.mp hi).2
  · intro i hi j hj he
    have he' := congrArg ZMod.val (e.injective he)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at he'
  · intro y hy
    let x : ZMod d := e.symm y
    have he : e (x.val : ZMod d) = y := by rw [ZMod.natCast_zmod_val]; exact e.apply_symm_apply y
    exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x),(hB _).mp (he.symm ▸ hy)⟩,he⟩
