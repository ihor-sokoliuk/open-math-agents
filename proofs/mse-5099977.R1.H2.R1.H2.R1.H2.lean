import OMAReductions.R_mse_5099977_R1_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk
namespace OMA.R_mse_5099977_R1_H2_R1_H2_R1
open Finset

/-- Inclusion-exclusion for one additional prime counts its hits only
among survivors. The extended squarefree modulus is q times d_T. -/
theorem survivor_hits (n : ℕ) (P R : Finset ℕ) {q : ℕ} (qp : q.Prime)
    (fresh : q ∉ R) (rp : ∀ r ∈ R, r.Prime) :
    (∑ T ∈ R.powerset, (-1:ℚ)^T.card *
      ((P.filter (fun p => n*p ≡ n^2-1 [MOD q*(∏ r ∈ T, r)])).card : ℚ)) =
    (((P.filter (fun p => ∀ r ∈ R, ¬ n*p ≡ n^2-1 [MOD r])).filter
      (fun p => n*p ≡ n^2-1 [MOD q])).card : ℚ) := by
  let Pq := P.filter (fun p => n*p ≡ n^2-1 [MOD q])
  have eq (T : Finset ℕ) (sub : T ⊆ R) :
      P.filter (fun p => n*p ≡ n^2-1 [MOD q*(∏ r ∈ T, r)])=
      Pq.filter (fun p => n*p ≡ n^2-1 [MOD ∏ r ∈ T, r]) := by
    have cp : q.Coprime (∏ r ∈ T, r) := Nat.coprime_prod_right_iff.mpr (by
      intro r rt
      apply qp.coprime_iff_not_dvd.mpr
      intro dvd
      exact fresh (((Nat.prime_dvd_prime_iff_eq qp (rp r (sub rt))).mp dvd) ▸ sub rt))
    ext p
    simp only [Pq,mem_filter,←Nat.modEq_and_modEq_iff_modEq_mul cp,and_assoc]
  have flip : (Pq.filter (fun p => ∀ r ∈ R, ¬n*p ≡ n^2-1 [MOD r]))=
      ((P.filter (fun p => ∀ r ∈ R, ¬n*p ≡ n^2-1 [MOD r])).filter (fun p => n*p ≡ n^2-1 [MOD q])) := by
    ext p; simp only [Pq,mem_filter]; tauto
  rw [←flip,←partial_count n Pq R rp]
  apply sum_congr rfl
  intro T ht
  rw [eq T (mem_powerset.mp ht)]

/-- Charge the survivors lost after activating the remaining moduli to
their individual prime progression counts. -/
theorem tail_charge (n : ℕ) (P R S : Finset ℕ) :
    let avoid (Q : Finset ℕ) := P.filter (fun p => ∀ q ∈ Q, ¬ n*p ≡ n^2-1 [MOD q])
    (avoid R).card ≤ (avoid S).card+
      ∑ q ∈ S \ R, ((avoid R).filter (fun p => n*p ≡ n^2-1 [MOD q])).card := by
  classical
  intro avoid
  let hit (q : ℕ) := (avoid R).filter (fun p => n*p ≡ n^2-1 [MOD q])
  have sub : avoid R ⊆ avoid S ∪ (S \ R).biUnion hit := by
    intro p hp
    obtain ⟨seed,keep⟩ := mem_filter.mp hp
    by_cases yes : ∀ q ∈ S, ¬ n*p ≡ n^2-1 [MOD q]
    · exact mem_union_left _ (mem_filter.mpr ⟨seed,yes⟩)
    · push Not at yes
      obtain ⟨q,qs,cong⟩ := yes
      have notR : q ∉ R := fun qr => keep q qr cong
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨qs,notR⟩,mem_filter.mpr ⟨hp,cong⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- The full sieve gives exactly the prime pairs. -/
theorem full_candidates {n : ℕ} (hn : 2 ≤ n) :
    let P := (Ioc n (2*n)).filter Nat.Prime
    let S := (Icc 2 n).filter (fun q => q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1)
    P.filter (fun p => ∀ q ∈ S, ¬ n*p ≡ n^2-1 [MOD q]) =
      P.filter (fun p => (n*(p-n)+1).Prime) := by
  intro P S
  apply Finset.filter_congr
  intro p mem
  obtain ⟨range,pp⟩ := mem_filter.mp mem
  have ⟨np,bound⟩ := Finset.mem_Ioc.mp range
  exact (prime_iff_avoids hn np bound pp).symm

theorem exact_sieve : H2 := by
  intro n hn P S A w G R sub L
  have rp : ∀ q ∈ R, q.Prime := fun q hq => (mem_filter.mp (sub hq)).2.1
  have centered := centered_count n P R rp
  dsimp only at centered
  have bound := tail_charge n P R S
  dsimp only at bound
  have exactS := full_candidates hn
  change P.filter (fun p => ∀ q ∈ S, ¬ n*p ≡ n^2-1 [MOD q]) =
      P.filter (fun p => (n*(p-n)+1).Prime) at exactS
  rw [exactS] at bound
  have tails :
      (∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r))) =
      ∑ q ∈ S \ R, ((((P.filter (fun p => ∀ r ∈ R, ¬ n*p ≡ n^2-1 [MOD r])).filter
         (fun p => n*p ≡ n^2-1 [MOD q])).card : ℕ) : ℚ) := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨qs,qr⟩ := mem_sdiff.mp hq
    exact survivor_hits n P R (mem_filter.mp qs).2.1 qr rp
  have ratBound : ((P.filter (fun p => ∀ q ∈ R, ¬ n*p ≡ n^2-1 [MOD q])).card : ℚ) ≤
      G+∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r)) := by
    rw [tails]
    dsimp [G]; exact_mod_cast bound
  constructor
  · dsimp [L,A,w] at *
    linarith only [centered,ratBound]
  · intro eq
    subst R
    rw [exactS] at centered
    dsimp [L,G,A,w]
    simpa using centered

end OMA.R_mse_5099977_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_5099977_R1_H2_R1_H2_R1.H2 := OMA.R_mse_5099977_R1_H2_R1_H2_R1.exact_sieve
