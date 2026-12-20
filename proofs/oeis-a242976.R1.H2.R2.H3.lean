import OMAReductions.R_oeis_a242976_R1_H2_R2

open OMA.S_oeis_a242976 Finset
open scoped Classical

/-- Every admissible ordered pair and its forced third coordinate come
from a nondecreasing triple. Taking a union of at most six pairs for each
triple automatically handles repetitions. -/
theorem OMA.solution : OMA.R_oeis_a242976_R1_H2_R2.H3 := by
  intro n w D
  let P : ℕ × ℕ × ℕ → Prop := fun x => 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2
  let S := (range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter P
  have memS (x : ℕ × ℕ × ℕ) : x ∈ S ↔ P x := by
    dsimp [S]
    rw [mem_filter]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    simp only [mem_product, mem_range]
    dsimp [P] at hp
    omega
  have hs : a n = S.card := by
    have he : {x | P x} = (S : Set (ℕ × ℕ × ℕ)) := Set.ext fun x => (memS x).symm
    change {x | P x}.ncard = S.card
    rw [he, Set.ncard_coe_finset]
  let pairs : ℕ × ℕ × ℕ → Finset (ℕ × ℕ) := fun x =>
    {(x.1,x.2.1), (x.1,x.2.2), (x.2.1,x.1), (x.2.1,x.2.2), (x.2.2,x.1), (x.2.2,x.2.1)}
  let Q : ℕ × ℕ → Prop := fun p => T p.1 ∧ T p.2 ∧ T (n-(p.1+p.2))
  have cover : D.filter Q ⊆ S.biUnion pairs := by
    rintro ⟨i,j⟩ hp
    simp only [D, Q, mem_filter, mem_product, mem_Ico] at hp
    obtain ⟨hi, ti, tj, tk⟩ := hp
    let k := n-(i+j)
    change T k at tk
    have hsum : i+j+k = n := by omega
    have hk : 0 < k := by omega
    apply mem_biUnion.mpr
    rcases le_total i j with hij | hji
    · rcases le_total j k with hjk | hkj
      · exact ⟨(i,j,k), (memS _).mpr ⟨by omega, hij, hjk, hsum, ti, tj, tk⟩, by simp [pairs]⟩
      rcases le_total i k with hik | hki
      · exact ⟨(i,k,j), (memS _).mpr ⟨by omega, hik, hkj, by change i+k+j = n; omega, ti, tk, tj⟩, by simp [pairs]⟩
      · exact ⟨(k,i,j), (memS _).mpr ⟨hk, hki, hij, by change k+i+j = n; omega, tk, ti, tj⟩, by simp [pairs]⟩
    · rcases le_total i k with hik | hki
      · exact ⟨(j,i,k), (memS _).mpr ⟨by omega, hji, hik, by change j+i+k = n; omega, tj, ti, tk⟩, by simp [pairs]⟩
      rcases le_total j k with hjk | hkj
      · exact ⟨(j,k,i), (memS _).mpr ⟨by omega, hjk, hki, by change j+k+i = n; omega, tj, tk, ti⟩, by simp [pairs]⟩
      · exact ⟨(k,j,i), (memS _).mpr ⟨hk, hkj, hji, by change k+j+i = n; omega, tk, tj, ti⟩, by simp [pairs]⟩
  have hb : (D.filter Q).card ≤ 6 * S.card := by
    calc
      _ ≤ (S.biUnion pairs).card := card_le_card cover
      _ ≤ ∑ x ∈ S, (pairs x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ S, 6 := sum_le_sum fun _ _ => card_le_six
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have he : (∑ p ∈ D, w p.1 * w p.2 * w (n-(p.1+p.2))) =
      ((D.filter Q).card : ℤ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun p _ => ?_
    dsimp [w, Q]
    by_cases hi : T p.1 <;> by_cases hj : T p.2 <;> simp [hi, hj]
  rw [he, hs]
  exact_mod_cast hb
