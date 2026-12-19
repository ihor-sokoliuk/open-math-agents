import OMAReductions.R_oeis_a057368_R1_H3_R2

-- Credit: @ihor-sokoliuk
open Finset OMA.R_oeis_a057368_R1_H3_R2
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R2.H2 := by
  intro n hn hn1
  let N (b : ℕ) := n^2+b^2
  let Q (b : ℕ) := (N b).minFac
  let Bad := (Ico 1 n).filter fun b => Even b ∧ IsPrimePow (N b) ∧ ¬(N b).Prime
  let Bases := (range (2*n)).filter fun q => q.Prime ∧ q%4=1 ∧ q^3<2*n^2
  have env (b : ℕ) (h : b∈Bad) :
      0 < b ∧ b<n ∧ (Q b).Prime ∧ Q b%4=1 ∧ (Q b)^3<2*n^2 ∧
      ∃ e : ℕ, 3≤e ∧ Q b^e=N b := by
    obtain ⟨ht,bev,hp,hnp⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    exact ⟨lo,hi,admissible_base hn hn1 lo hi bev hp hnp⟩
  apply card_le_card_of_injOn Q
  · intro b hb
    obtain ⟨lo,hi,hq,hqm,lim,_⟩ := env b hb
    have v : Q b < 2*n := by
      by_contra! h
      have l := Nat.pow_le_pow_left h 3
      have hnpos := hn.two_le
      nlinarith [Nat.mul_le_mul_right (n^2) hnpos]
    exact mem_filter.mpr ⟨mem_range.mpr v,hq,hqm,lim⟩
  · intro i hi j hj eq
    obtain ⟨li,ui,hq,_,_,e,_,ei⟩ := env i hi
    obtain ⟨lj,uj,_,_,_,f,_,fj⟩ := env j hj
    rw [←eq] at fj
    have win (b : ℕ) (lo : 0 < b) (hi : b<n) : n^2<N b ∧ N b<2*n^2 := by
      have sl := Nat.pow_lt_pow_left hi (by decide : 2≠0)
      have sb := Nat.pow_pos lo (n := 2)
      dsimp [N]; omega
    obtain ⟨e1,e2⟩ := win i li ui
    obtain ⟨f1,f2⟩ := win j lj uj
    have ef := unique_power (A := n^2) hq.two_le (ei ▸ e1) (ei ▸ e2) (fj ▸ f1) (fj ▸ f2)
    have same : N i=N j := by rw [←ei,←fj,ef]
    dsimp [N] at same
    nlinarith [sq_nonneg ((i : ℤ)-j)]
