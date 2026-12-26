import OMAReductions.R_oeis_a134143_R1

-- Credit: @ihor-sokoliuk
/-!
# Twin-prime centers and the full representation count

This treats the tail in the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a134143.R1.lean

A center 6k contributes a pair sum 12k. The exceptional center 4
contributes 8, so it shifts all the other ranks by one but cannot
participate in a sum with target 12k. Counting the smaller summand
once, including equality, recovers the exact multiplicity.
-/

namespace OMA.R_oeis_a134143_R1_H2_R2
open Finset OMA.S_oeis_a134143

/-- Exact identity for every actual twin center, including in the
hypothetical case of only finitely many twin primes. -/
def H1 : Prop :=
  let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
  ∀ k, C k → countRepresentations (Nat.count C k + 2) =
    ((Icc 1 (k/2)).filter fun a => C a ∧ C (k-a)).card

/-- The enumeration must not run out of genuine centers. -/
def H2 : Prop :=
  {k : ℕ | (6*k-1).Prime ∧ (6*k+1).Prime}.Infinite

/-- An additive covering problem with a finite arithmetic cutoff. -/
def H3 : Prop :=
  let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
  ∀ k, C k → 1999 ≤ ((range k).filter C).card → ∃ a b, C a ∧ C b ∧ a+b=k

theorem positive {k : ℕ} (hk : (6*k-1).Prime ∧ (6*k+1).Prime) : 0 < k := by
  have := hk.1.two_le
  omega

theorem center_iff {k : ℕ} (hk : 0 < k) :
    ((6*k-1).Prime ∧ (6*k-1+2).Prime) ↔ (6*k-1).Prime ∧ (6*k+1).Prime := by
  rw [show 6*k-1+2 = 6*k+1 by omega]

theorem classify {p : ℕ} (hp : p.Prime ∧ (p+2).Prime) :
    p = 3 ∨ ∃ k, ((6*k-1).Prime ∧ (6*k+1).Prime) ∧ p = 6*k-1 := by
  by_cases h : p = 3
  · exact Or.inl h
  have lo := hp.1.two_le
  have odd := hp.1.eq_two_or_odd
  have odd' := hp.2.eq_two_or_odd
  have h2 : 2 ∣ p+1 := by omega
  have h3 : ¬ 3 ∣ p := fun d => h ((Nat.dvd_prime_two_le hp.1 (by decide)).mp d).symm
  have h3' : ¬ 3 ∣ p+2 := fun d => by
    have := (Nat.dvd_prime_two_le hp.2 (by decide)).mp d
    omega
  have div : 3 ∣ p+1 := by
    have bound : p % 3 < 3 := Nat.mod_lt _ (by decide)
    have eq := Nat.mod_add_div p 3
    interval_cases h : p % 3
    · exact (h3 (Nat.dvd_of_mod_eq_zero h)).elim
    · exact (h3' ⟨p/3+1,by omega⟩).elim
    exact ⟨p/3+1,by omega⟩
  obtain ⟨k,hk⟩ := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 div
  have eq : p = 6*k-1 := by omega
  refine Or.inr ⟨k,(center_iff (by omega)).mp ?_,eq⟩
  rwa [← eq]

/-- Count the exceptional pair once and count smaller positive parameters.
The open interval between consecutive candidate lower primes is empty of twins. -/
theorem rank {k : ℕ} (hk : 0 < k) :
    let T := fun p : ℕ => p.Prime ∧ (p+2).Prime
    let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
    Nat.count T (6*k-1) = Nat.count C k + 1 := by
  intro T C
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      unfold T C
      decide
    have step : Nat.count T (6*(k+1)-1) = Nat.count T ((6*k-1)+1) := by
      refine le_antisymm (le_of_not_gt ?_) (Nat.count_monotone T (by omega))
      intro more
      obtain ⟨p,⟨lo,hi⟩,hp⟩ := Nat.exists_of_count_lt_count more
      rcases classify hp with rfl|⟨j,_,eq⟩ <;> omega
    rw [step,Nat.count_succ,Nat.count_succ,ih (by omega)]
    have eq : T (6*k-1) ↔ C k := center_iff (by omega)
    rw [if_congr eq rfl rfl]
    omega

theorem rank_sum {k : ℕ} (hk : (6*k-1).Prime ∧ (6*k+1).Prime) :
    let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
    twinPrimeSum (Nat.count C k + 2) = 12*k := by
  intro C
  let T := fun p : ℕ => p.Prime ∧ (p+2).Prime
  have t : T (6*k-1) := (center_iff (positive hk)).mpr hk
  have e : Nat.count C k + 2 - 1 = Nat.count T (6*k-1) := by rw [rank (positive hk)]; rfl
  change Nat.nth T (Nat.count C k + 2 - 1) + (Nat.nth T (Nat.count C k + 2 - 1) + 2) = 12*k
  rw [e,Nat.nth_count t]
  have := positive hk
  omega

theorem target_min {n : ℕ} (nonempty : 0 < countRepresentations n) : 4 ≤ twinPrimeSum n := by
  have min (i : ℕ) : 2 ≤ twinPrimeSum i := by unfold twinPrimeSum; dsimp; omega
  unfold countRepresentations at nonempty
  obtain ⟨⟨i,j⟩,h⟩ := card_pos.mp nonempty
  obtain ⟨_,_,eq⟩ := mem_filter.mp h
  change twinPrimeSum i + twinPrimeSum j = twinPrimeSum n at eq
  have := min i
  have := min j
  omega

/-- Finite exhaustion would force a target of 2, below any sum of two
terms. This uses the actual default of Nat.nth. -/
theorem necessary : OMA.R_oeis_a134143_R1.H2 → H2 := by
  intro tail finite
  let T := fun p : ℕ => p.Prime ∧ (p+2).Prime
  let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
  have fin : (Set.ofPred T).Finite := by
    refine ((Set.Finite.image (fun k => 6*k-1)
      (show (Set.ofPred C).Finite from finite)).insert 3).subset ?_
    intro p hp
    rcases classify hp with rfl|⟨k,hk,eq⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨k,hk,eq.symm⟩
  let n := fin.toFinset.card + 2001
  have zero : Nat.nth T (n-1) = 0 := Nat.nth_of_card_le fin (by unfold n; omega)
  have sum : twinPrimeSum n = 2 := by
    change Nat.nth T (n-1) + (Nat.nth T (n-1) + 2) = 2
    rw [zero]
  have h := target_min (tail n (by unfold n; omega))
  omega

/-- Sorting the two parameters introduces no factor of two on the diagonal. -/
theorem split_iff (bridge : H1) {k : ℕ} (hk : (6*k-1).Prime ∧ (6*k+1).Prime) :
    let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
    0 < countRepresentations (Nat.count C k + 2) ↔ ∃ a b, C a ∧ C b ∧ a+b=k := by
  intro C
  rw [bridge k hk,card_pos]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨bounds,ca,cb⟩ := mem_filter.mp ha
    have := mem_Icc.mp bounds
    exact ⟨a,k-a,ca,cb,by omega⟩
  rintro ⟨a,b,ca,cb,rfl⟩
  have pa := positive ca
  have pb := positive cb
  rcases le_total a b with h|h
  · refine ⟨a,mem_filter.mpr ⟨mem_Icc.mpr (by omega),ca,?_⟩⟩
    rwa [Nat.add_sub_cancel_left]
  refine ⟨b,mem_filter.mpr ⟨mem_Icc.mpr (by omega),cb,?_⟩⟩
  rwa [Nat.add_sub_cancel]

/-- The two arithmetic conditions are individually necessary and jointly
sufficient. The two-index offset accounts for indexing from one and the pair (3,5). -/
theorem criterion (bridge : H1) : OMA.R_oeis_a134143_R1.H2 ↔ H2 ∧ H3 := by
  let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
  constructor
  · intro tail
    refine ⟨necessary tail,?_⟩
    intro k hk cutoff
    apply (split_iff bridge hk).mp
    apply tail
    rw [Nat.count_eq_card_filter_range]
    omega
  rintro ⟨inf,cover⟩ n hn
  have many : (Set.ofPred C).Infinite := inf
  let k := Nat.nth C (n-2)
  have hk : C k := Nat.nth_mem_of_infinite many _
  have idx : Nat.count C k = n-2 := Nat.count_nth_of_infinite many _
  have cutoff : 1999 ≤ ((range k).filter C).card := by
    rw [← Nat.count_eq_card_filter_range,idx]
    omega
  have hit : 0 < countRepresentations (Nat.count C k + 2) :=
    (split_iff bridge hk).mpr (cover k hk cutoff)
  rwa [idx,Nat.sub_add_cancel (by omega : 2 ≤ n)] at hit

theorem main : H1 → H2 → H3 → OMA.R_oeis_a134143_R1.H2 :=
  fun bridge inf cover => (criterion bridge).mpr ⟨inf,cover⟩

end OMA.R_oeis_a134143_R1_H2_R2
