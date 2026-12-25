import OMAReductions.R_oeis_a081237_R1

/-!
# A one-sided correlation test for the positive Möbius branch

On 0 < a < n write b = 2n - a. Four times the positive pair
count is the squarefree pair count Q plus three signed sums S.
A uniform square-divisor estimate gives 9Q ≥ n - 11. Thus the
exact comparison S > -Q is needed only when 9S + n ≤ 11.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a081237_R1_H1_R2

open ArithmeticFunction Finset

/-- Only the lower tail of the combined signed sum requires analysis. -/
def H1 : Prop := ∀ n : ℕ, 21 < n → Squarefree n → moebius n = 1 →
  let S : ℤ :=
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)) +
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)^2) +
    (∑ a ∈ Ioo 0 n, moebius a^2 * moebius (2*n-a))
  let Q : ℤ := ((Ioo 0 n).filter
    (fun a => Squarefree a ∧ Squarefree (2*n-a))).card
  9*S + n ≤ 11 → -Q < S

/-- A uniform bound for the number of positive nonsquarefree integers up to x. -/
def H2 : Prop := ∀ x : ℕ,
  9 * ((Ioc 0 x).filter (fun a => ¬ Squarefree a)).card ≤ 4*x + 6

/-- A bad pair is charged to its left endpoint if possible, otherwise
to its right endpoint. The two endpoint ranges are disjoint. -/
theorem squarefree_pairs (sieve : H2) (n : ℕ) (hn : 0 < n) :
  let Q : ℤ := ((Ioo 0 n).filter
    (fun a => Squarefree a ∧ Squarefree (2*n-a))).card
  n - (11:ℤ) ≤ 9*Q := by
  let F (a : ℕ) := Squarefree a ∧ Squarefree (2*n-a)
  let A := (Ioo 0 n).filter (fun a => ¬ F a)
  let B := (Ioc 0 (2*n-1)).filter (fun a => ¬ Squarefree a)
  let f (a : ℕ) := if Squarefree a then 2*n-a else a
  have inj : A.card ≤ B.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨h,hf⟩ := mem_filter.mp ha
      obtain ⟨ha₁,ha₂⟩ := mem_Ioo.mp h
      dsimp only [f]
      split_ifs with hs
      · exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), fun hb => hf ⟨hs,hb⟩⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hs⟩
    · intro a ha b hb eq
      obtain ⟨ha₁,ha₂⟩ := mem_Ioo.mp (mem_filter.mp ha).1
      obtain ⟨hb₁,hb₂⟩ := mem_Ioo.mp (mem_filter.mp hb).1
      dsimp only [f] at eq
      split_ifs at eq <;> omega
  have parts : ((Ioo 0 n).filter F).card + A.card = n-1 := by
    rw [show A = (Ioo 0 n).filter (fun a => ¬ F a) from rfl, card_filter_add_card_filter_not]
    simp
  have hB : 9*B.card ≤ 4*(2*n-1)+6 := sieve _
  change (n:ℤ) - 11 ≤ 9 * (((Ioo 0 n).filter F).card : ℤ)
  omega

/-- The indicator identity uses all three possible values, including zero. -/
theorem indicator (a b : ℕ) :
    4 * (if moebius a = 1 ∧ moebius b = 1 then (1:ℤ) else 0) =
      (if Squarefree a ∧ Squarefree b then (1:ℤ) else 0) +
      (moebius a * moebius b + moebius a * moebius b^2 + moebius a^2 * moebius b) := by
  have vals (m : ℕ) : moebius m = -1 ∨ moebius m = 0 ∨ moebius m = 1 := by
    have h := abs_le.mp (abs_moebius_le_one (n:=m))
    omega
  simp only [← moebius_ne_zero_iff_squarefree]
  rcases vals a with h | h | h <;> rcases vals b with k | k | k <;> norm_num [h,k]

theorem expansion (n : ℕ) :
  let S : ℤ :=
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)) +
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)^2) +
    (∑ a ∈ Ioo 0 n, moebius a^2 * moebius (2*n-a))
  let Q : ℤ := ((Ioo 0 n).filter
    (fun a => Squarefree a ∧ Squarefree (2*n-a))).card
  4 * (((Ioo 0 n).filter
    (fun a => moebius a = 1 ∧ moebius (2*n-a) = 1)).card : ℤ) = Q + S := by
  have h := sum_congr (s₁ := Ioo 0 n) rfl (fun a _ => indicator a (2*n-a))
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one] at h
  exact h

/-- This comparison is exact for every center. -/
theorem criterion (n : ℕ) :
  let S : ℤ :=
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)) +
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)^2) +
    (∑ a ∈ Ioo 0 n, moebius a^2 * moebius (2*n-a))
  let Q : ℤ := ((Ioo 0 n).filter
    (fun a => Squarefree a ∧ Squarefree (2*n-a))).card
  (-Q < S) ↔
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1 := by
  let T := (Ioo 0 n).filter (fun a => moebius a = 1 ∧ moebius (2*n-a) = 1)
  have h := expansion n
  dsimp only at h ⊢
  have iffT : T.Nonempty ↔
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1 := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨hm,h1,h2⟩ := mem_filter.mp ha
      obtain ⟨h0,hn⟩ := mem_Ioo.mp hm
      refine ⟨n-a,by omega,by omega,?_,?_⟩
      · rwa [show n-(n-a) = a by omega]
      · rwa [show n+(n-a) = 2*n-a by omega]
    · rintro ⟨k,h0,hn,h1,h2⟩
      refine ⟨n-k, mem_filter.mpr ⟨mem_Ioo.mpr (by omega), h1, ?_⟩⟩
      rwa [show 2*n-(n-k) = n+k by omega]
  rw [← iffT, ← card_pos]
  dsimp only [T]
  omega

/-- A sufficient condition, with no need to compute the squarefree count. -/
theorem sufficient (sieve : H2) (n : ℕ) (hn : 0 < n) :
  let S : ℤ :=
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)) +
    (∑ a ∈ Ioo 0 n, moebius a * moebius (2*n-a)^2) +
    (∑ a ∈ Ioo 0 n, moebius a^2 * moebius (2*n-a))
  11 < 9*S + n →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1 := by
  dsimp only
  intro hl
  have h := squarefree_pairs sieve n hn
  have c := criterion n
  dsimp only at h c
  apply c.mp
  omega

theorem main : H1 → H2 → OMA.R_oeis_a081237_R1.H1 := by
  intro tail sieve n hn hsq hmu
  have t := tail n hn hsq hmu
  have s := sufficient sieve n (by omega)
  have c := criterion n
  dsimp only at t s c
  by_contra bad
  have hb := mt s bad
  exact bad (c.mp (t (le_of_not_gt hb)))

theorem necessary (h : OMA.R_oeis_a081237_R1.H1) : H1 := by
  intro n hn hsq hmu
  dsimp only
  intro _
  have c := criterion n
  dsimp only at c
  exact c.mpr (h n hn hsq hmu)

end OMA.R_oeis_a081237_R1_H1_R2

