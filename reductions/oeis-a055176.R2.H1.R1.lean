import OMAReductions.R_oeis_a055176_R2

-- Credit: @ihor-sokoliuk

/-! # A055176 via long displacements in the first-occurrence order

At stage t let N(t) count distinct labels, with τ(r) its first time at
least r. The one-based rank i contributes above N(t)+D exactly from
τ(i) up to, but excluding, τ(a(i)−D). No inverse of a is needed.

At T=k² the band of width Kk costs at most Kk³ in total. Removing K
initial stages from each remaining interval costs at most K(1+10k³)
by the parent square bound. Thus even after both deletions the same
unbounded-growth question results. -/

open Finset OMA.S_oeis_a055176

namespace OMA.R_oeis_a055176_R2_H1_R1

/-- Count all stages strictly before T by rank, for any vertical margin D. -/
def H1 : Prop :=
  ∀ T D : ℕ,
    let N := fun t => (stage t).toFinset.card
    let τ := fun r : ℕ => sInf {t : ℕ | r ≤ N t}
    (∑ t ∈ range T, ((stage t).toFinset.filter fun x => N t + D < x).card) =
      ∑ i ∈ Icc 1 (N T), (min T (τ (a i - D)) - τ i)

/-- Positive contributions must persist for more than K stages even
with the population threshold raised by Kk. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ,
    let N := fun t => (stage t).toFinset.card
    let τ := fun r : ℕ => sInf {t : ℕ | r ≤ N t}
    K * (1+k^3) < ∑ i ∈ Icc 1 (N (k*k)), (min (k*k) (τ (a i - K*k)) - τ i - K)

lemma band (T D : ℕ) :
    let N := fun t => (stage t).toFinset.card
    (∑ t ∈ range T, ((stage t).toFinset.filter fun x => N t < x).card) ≤
      (∑ t ∈ range T, ((stage t).toFinset.filter fun x => N t+D < x).card) + T*D := by
  let N := fun t => (stage t).toFinset.card
  have h (t : ℕ) : ((stage t).toFinset.filter fun x => N t < x).card ≤
      ((stage t).toFinset.filter fun x => N t+D < x).card + D := by
    have sub : ((stage t).toFinset.filter fun x => N t < x) ⊆
        ((stage t).toFinset.filter fun x => N t+D < x) ∪ Ioc (N t) (N t+D) := by
      intro x hx
      obtain ⟨hm, hl⟩ := mem_filter.mp hx
      rcases lt_or_ge (N t + D) x with hg | hg
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,hg⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨hl,hg⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (by simp) _))
  have bound := sum_le_sum (s := range T) (fun t _ => h t)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_range] at bound
  exact bound

lemma trim (S : Finset ℕ) (g : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ S, g i ≤ (∑ i ∈ S, (g i - K)) + K*S.card := by
  have h := sum_le_sum (s := S) (fun i _ => show g i ≤ g i - K + K by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm S.card] at h
  exact h

theorem necessary (identity : H1) (many : OMA.R_oeis_a055176_R2.H1) : H2 := by
  intro K
  obtain ⟨k, hk⟩ := many (12*K)
  refine ⟨k, ?_⟩
  let N := fun t => (stage t).toFinset.card
  let τ := fun r : ℕ => sInf {t : ℕ | r ≤ N t}
  let g := fun i => min (k*k) (τ (a i - K*k)) - τ i
  let S := Icc 1 (N (k*k))
  have hS : S.card ≤ 1+10*k^3 := by
    simpa [S,N] using OMA.R_oeis_a055176_R2.square_bound k
  have total := band (k*k) (K*k)
  dsimp only at total
  rw [identity (k*k) (K*k)] at total
  have upper : (∑ t ∈ range (k*k), ((stage t).toFinset.filter fun x => N t < x).card) ≤
      (∑ i ∈ S, (g i - K)) + (11*K)*(1+k^3) := by
    calc
      _ ≤ (∑ i ∈ S, g i) + (k*k)*(K*k) := total
      _ ≤ (∑ i ∈ S, (g i - K)) + K*S.card + (k*k)*(K*k) :=
        Nat.add_le_add_right (trim S g K) _
      _ ≤ (∑ i ∈ S, (g i - K)) + K*(1+10*k^3) + (k*k)*(K*k) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left K hS) _) _
      _ ≤ _ := by nlinarith
  have h := hk.trans_le upper
  rw [show 12*K*(1+k^3) = K*(1+k^3)+(11*K)*(1+k^3) by ring] at h
  exact Nat.lt_of_add_lt_add_right h

theorem main : H1 → H2 → OMA.R_oeis_a055176_R2.H1 := by
  intro identity long K
  obtain ⟨k, hk⟩ := long K
  refine ⟨k, ?_⟩
  let N := fun t => (stage t).toFinset.card
  let τ := fun r : ℕ => sInf {t : ℕ | r ≤ N t}
  calc
    _ < ∑ i ∈ Icc 1 (N (k*k)), (min (k*k) (τ (a i - K*k)) - τ i - K) := hk
    _ ≤ ∑ i ∈ Icc 1 (N (k*k)), (min (k*k) (τ (a i - K*k)) - τ i) :=
      sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = ∑ t ∈ range (k*k), ((stage t).toFinset.filter fun x => N t + K*k < x).card :=
      (identity (k*k) (K*k)).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      apply card_le_card
      intro x hx
      obtain ⟨hm, hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm, (Nat.le_add_right (N t) (K*k)).trans_lt hl⟩

end OMA.R_oeis_a055176_R2_H1_R1
