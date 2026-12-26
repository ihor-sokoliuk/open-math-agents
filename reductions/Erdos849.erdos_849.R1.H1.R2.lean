import OMAReductions.R_Erdos849_erdos_849_R1

/-!
Credit: @ihor-sokoliuk
Parent source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos849.erdos_849.R1.lean

The open problem asks for arbitrarily long integer chains. The column
coordinate decreases, so slopes are measured as row gain per column lost.
The sign of the secant comparison matters for the packing estimate.
-/

namespace OMA.R_Erdos849_erdos_849_R1_H1_R2

open Finset

def H1 : Prop := ∀ t : ℕ, 5 ≤ t → ∃ n k : ℕ → ℕ,
  (∀ i < t, 1 ≤ k i ∧ 2 * k i ≤ n i) ∧
  (∀ i j, i < j → j < t → n i < n j ∧ k j < k i) ∧
    (∀ i < t, (n 0 + 1).ascFactorial (n i - n 0) * (k 0).descFactorial (k 0 - k i) =
      (n 0 - k 0 + 1).ascFactorial (n i - n 0 + (k 0 - k i))) ∧
    (∀ i j p q, i < j → j ≤ p → p < q → q < t →
      (n j - n i) * (k p - k q) < (n q - n p) * (k i - k j)) ∧
    (∀ i j p q, i < j → j < t → p < q → q < t →
      n j - n i = n q - n p → k i - k j = k p - k q → i = p ∧ j = q) ∧
    (∀ D E : ℕ, t - 1 ≤ D*E + (n (t-1) - n 0) / (D+1) + (k 0 - k (t-1)) / (E+1))

def H2 : Prop := ∀ (t : ℕ) (n k : ℕ → ℕ), 0 < t →
  (∀ i < t, 1 ≤ k i ∧ 2 * k i ≤ n i) →
  (∀ i j, i < j → j < t → n i < n j ∧ k j < k i) →
  ((∀ i < t, (n i).choose (k i) = (n 0).choose (k 0)) ↔
    (∀ i < t, (n 0 + 1).ascFactorial (n i - n 0) * (k 0).descFactorial (k 0 - k i) =
      (n 0 - k 0 + 1).ascFactorial (n i - n 0 + (k 0 - k i))) ∧
    (∀ i j p q, i < j → j ≤ p → p < q → q < t →
      (n j - n i) * (k p - k q) < (n q - n p) * (k i - k j)))

section

variable {t : ℕ} {n k : ℕ → ℕ}
  (hs : ∀ i j, i < j → j < t → n i < n j ∧ k j < k i)
  (hsec : ∀ i j p q, i < j → j ≤ p → p < q → q < t →
    (n j - n i) * (k p - k q) < (n q - n p) * (k i - k j))

include hs hsec in
lemma earlier_gap {i j p q : ℕ} (hij : i < j) (hj : j < t) (hpq : p < q) (hq : q < t)
    (hr : n j - n i = n q - n p) (hc : k i - k j = k p - k q) (hip : i < p) : False := by
  by_cases h : j ≤ p
  · have hlt := hsec i j p q hij h hpq hq
    rw [hr, hc] at hlt
    exact lt_irrefl _ hlt
  have hip' := hs i p hip (hpq.trans hq)
  have hij' := hs i j hij hj
  have hpq' := hs p q hpq hq
  have hjq : j < q := by
    rcases lt_trichotomy j q with hjq | he | hqj
    · exact hjq
    · subst q; omega
    · have := hs q j hqj hj
      omega
  have hlt := hsec i p j q hip (by omega) hjq hq
  rw [show n p - n i = n q - n j by omega,
      show k i - k p = k j - k q by omega] at hlt
  exact lt_irrefl _ hlt

include hs hsec in
lemma sidon {i j p q : ℕ} (hij : i < j) (hj : j < t) (hpq : p < q) (hq : q < t)
    (hr : n j - n i = n q - n p) (hc : k i - k j = k p - k q) : i = p ∧ j = q := by
  have he : i = p := le_antisymm
    (le_of_not_gt (earlier_gap hs hsec hpq hq hij hj hr.symm hc.symm))
    (le_of_not_gt (earlier_gap hs hsec hij hj hpq hq hr hc))
  subst p
  have := hs i j hij hj
  have := hs i q hpq hq
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j q with h | h | h
  · have := hs j q h hq; omega
  · exact h
  · have := hs q j h hj; omega

lemma long_steps (u : ℕ → ℕ) (m D : ℕ) :
    ((range m).filter fun i => D < u i).card ≤ (∑ i ∈ range m, u i) / (D+1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ = ∑ _i ∈ (range m).filter (fun i => D < u i), (D+1) := by simp
    _ ≤ ∑ i ∈ (range m).filter (fun i => D < u i), u i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

include hs hsec in
lemma packing (D E : ℕ) :
    t - 1 ≤ D*E + (n (t-1) - n 0) / (D+1) + (k 0 - k (t-1)) / (E+1) := by
  let m := t - 1
  let u := fun i => n (i+1) - n i
  let v := fun i => k i - k (i+1)
  have ht (r : ℕ) (hr : r ≤ m) :
      (∑ i ∈ range r, u i) + n 0 = n r ∧ (∑ i ∈ range r, v i) + k r = k 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hi := ih (by omega)
      have := hs r (r+1) (by omega) (by unfold m at hr; omega)
      rw [sum_range_succ, sum_range_succ]
      simp only [u, v]
      simp only [u, v] at hi
      omega
  let A := (range m).filter (fun i => u i ≤ D ∧ v i ≤ E)
  let B := (range m).filter (fun i => D < u i)
  let C := (range m).filter (fun i => E < v i)
  have ha : A.card ≤ D * E := by
    rw [← card_range D, ← card_range E, ← card_product]
    apply card_le_card_of_injOn (fun i => (u i - 1, v i - 1))
    · intro i hi
      obtain ⟨_, hu, hv⟩ := mem_filter.mp hi
      have hir := mem_range.mp (mem_filter.mp hi).1
      have := hs i (i+1) (by omega) (by unfold m at hir; omega)
      simp only [mem_coe, mem_product, mem_range]
      unfold u v at *
      omega
    · intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      unfold m at hi' hj'
      have hni := hs i (i+1) (by omega) (by omega)
      have hnj := hs j (j+1) (by omega) (by omega)
      simp only [Prod.mk.injEq, u, v] at he
      exact (sidon hs hsec (show i < i+1 by omega) (by omega) (show j < j+1 by omega)
        (by omega) (by omega) (by omega)).1
  have hb : B.card ≤ (n m - n 0) / (D+1) := by
    have h := long_steps u m D
    rwa [show (∑ i ∈ range m, u i) = n m - n 0 by have := ht m le_rfl; omega] at h
  have hc : C.card ≤ (k 0 - k m) / (E+1) := by
    have h := long_steps v m E
    rwa [show (∑ i ∈ range m, v i) = k 0 - k m by have := ht m le_rfl; omega] at h
  have hall : range m ⊆ A ∪ B ∪ C := by
    intro i hi
    simp only [mem_union, A, B, C, mem_filter, hi, true_and]
    omega
  have hcard := card_le_card hall
  rw [card_range] at hcard
  exact hcard.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ha hb)) hc))

end

/-- The weak within-row comparison follows the parent column argument.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos849.erdos_849.R1.lean -/
lemma antichain {n m i j : ℕ} (hnm : n < m) (hi : 1 ≤ i) (hin : 2*i ≤ n)
    (hjm : 2*j ≤ m) (he : n.choose i = m.choose j) : j < i := by
  by_contra! hij
  have haux : ∀ s, i ≤ s → 2*s ≤ m → m.choose i ≤ m.choose s := by
    intro s hs hsm
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hstep : n.choose i < (n+1).choose i := by
    rw [Nat.choose_succ_left _ _ hi]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact hstep.not_ge ((Nat.choose_le_choose i hnm).trans ((haux j hij hjm).trans he.ge))

/-- The product and packing problem is necessary as well as sufficient. -/
theorem chain_of_rows (htest : H2) (h : OMA.R_Erdos849_erdos_849_R1.H1) : H1 := by
  classical
  intro t ht
  obtain ⟨a,s,hcard,hrows⟩ := h t ht
  choose! col hcol using hrows
  let n := fun i => if hi : i < t then s.orderEmbOfFin rfl ⟨i,hi.trans_le hcard⟩ else 0
  let k := fun i => col (n i)
  have hrow (i : ℕ) (hi : i < t) : n i ∈ s := by
    simp only [n, dif_pos hi]
    exact s.orderEmbOfFin_mem _ _
  have hval (i : ℕ) (hi : i < t) : 1 ≤ k i ∧ 2*k i ≤ n i ∧ (n i).choose (k i) = a :=
    hcol _ (hrow i hi)
  have hv (i : ℕ) (hi : i < t) : 1 ≤ k i ∧ 2*k i ≤ n i := ⟨(hval i hi).1, (hval i hi).2.1⟩
  have hs (i j : ℕ) (hij : i < j) (hj : j < t) : n i < n j ∧ k j < k i := by
    have hi := hij.trans hj
    have hlt : n i < n j := by
      simp only [n, dif_pos hi, dif_pos hj]
      exact (s.orderEmbOfFin rfl).strictMono (show (⟨i,hi.trans_le hcard⟩ : Fin s.card) <
        ⟨j,hj.trans_le hcard⟩ from hij)
    exact ⟨hlt, antichain hlt (hv i hi).1 (hv i hi).2 (hv j hj).2
      ((hval i hi).2.2.trans (hval j hj).2.2.symm)⟩
  have h0 : 0 < t := by omega
  obtain ⟨hprod,hsec⟩ := (htest t n k h0 hv hs).mp
    (fun i hi => (hval i hi).2.2.trans (hval 0 h0).2.2.symm)
  exact ⟨n,k,hv,hs,hprod,hsec,fun _ _ _ _ => sidon hs hsec,packing hs hsec⟩

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1.H1 := by
  intro h ht t h5
  obtain ⟨n,k,hv,hs,hprod,hsec,_,_⟩ := h t h5
  have he := (ht t n k (by omega) hv hs).mpr ⟨hprod,hsec⟩
  refine ⟨(n 0).choose (k 0), (range t).image n, ?_, ?_⟩
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((hs i j h hj').1.ne hij).elim
    · exact h
    · exact ((hs j i h hi').1.ne hij.symm).elim
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hlt := mem_range.mp hi
    exact ⟨k i,(hv i hlt).1,(hv i hlt).2,he i hlt⟩

end OMA.R_Erdos849_erdos_849_R1_H1_R2

