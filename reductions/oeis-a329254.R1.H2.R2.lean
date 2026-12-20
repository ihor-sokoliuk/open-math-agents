import OMAReductions.R_oeis_a329254_R1
import Mathlib

/-!
# Reflecting decimal prefixes to search for short base-n palindromes

Credit: @ihor-sokoliuk

A positive decimal prefix gives one even-length reflection and ten
odd-length reflections. Below n cubed we only need prefixes of square
less than n cubed. In the other base both digit lengths can be tested
with a single remainder comparison.
-/

namespace OMA.R_oeis_a329254_R1_H2_R2

open OMA.S_oeis_a329254

/-- Residual finite search on the other bases. Code 10 denotes no middle
digit and codes 0 through 9 give the decimal middle digit itself. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ t : ℕ, let T := 10 ^ (t + 2); ¬ (n = T + 2 ∨ n = T + 4 ∨ n = 3 * T + 5 ∨ n = 4 * T + 9)) →
    let w (u c : ℕ) :=
      let x := Nat.digits 10 u
      (if c = 10 then u else 10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse
    let W := (Finset.Icc 1 (Nat.sqrt (n ^ 3 - 1))).biUnion fun u =>
      (Finset.range 11).image (w u)
    ∃ k ∈ W, n ≤ k ∧ k < n ^ 3 ∧ k % n = k / (if k < n ^ 2 then n else n ^ 2)

/-- Four infinite families where the witness can always be chosen to
have three digits in base n, with a different middle digit. -/
def H2 : Prop :=
  ∀ t n : ℕ, let T := 10 ^ (t + 2)
    (n = T + 2 ∨ n = T + 4 ∨ n = 3 * T + 5 ∨ n = 4 * T + 9) →
      ∃ k : ℕ, n ^ 2 ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k ∧
        (k / n) % n ≠ k % n

/-- The middle digit is not constrained in the three-digit case. -/
lemma residue_iff {n k : ℕ} (hn : 1 < n) (lo : n ≤ k) (hi : k < n ^ 3) :
    IsPalindromeIn n k ↔ k % n = k / (if k < n ^ 2 then n else n ^ 2) := by
  have pos : 0 < n := by omega
  have h := Nat.div_pos lo pos
  unfold IsPalindromeIn
  rw [Nat.digits_def' hn (by omega : 0 < k)]
  split_ifs with hlt
  · have u : k / n < n := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [sq] using hlt)
    rw [Nat.digits_of_lt _ _ h.ne' u]
    simp [eq_comm]
  have h2 : 0 < k / n ^ 2 := Nat.div_pos (by omega) (by positivity)
  have h3 : k / n ^ 2 < n :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < n ^ 2)).mpr (by rw [mul_comm, ← pow_succ]; exact hi)
  rw [Nat.digits_def' hn h, Nat.div_div_eq_div_mul, ← sq,
    Nat.digits_of_lt _ _ h2.ne' h3]
  simp [eq_comm]

/-- Split a reversed list at the middle. The left part is the reverse
of the right part, in keeping with the order of Nat.digits. -/
lemma split_palindrome {l : List ℕ} (h : l.reverse = l) :
    ∃ x m : List ℕ, m.length ≤ 1 ∧ l = x.reverse ++ m ++ x := by
  induction List.Palindrome.of_reverse_eq h with
  | nil => exact ⟨[], [], by simp⟩
  | singleton a => exact ⟨[], [a], by simp⟩
  | cons_concat a hp ih =>
    obtain ⟨x, m, hm, rfl⟩ := ih hp.reverse_eq
    exact ⟨x ++ [a], m, hm, by simp [List.reverse_append, List.append_assoc]⟩

lemma prefix_digits {k : ℕ} (hk : 10 ≤ k) {x m : List ℕ}
    (hm : m.length ≤ 1) (eq : Nat.digits 10 k = x.reverse ++ m ++ x) :
    0 < Nat.ofDigits 10 x ∧ Nat.digits 10 (Nat.ofDigits 10 x) = x ∧
      ∀ c ∈ m, c < 10 := by
  have hx : x ≠ [] := by
    intro h
    subst x
    simp at eq
    have len : (Nat.digits 10 k).length ≤ 1 := eq ▸ hm
    have := (Nat.lt_base_pow_length_digits (by decide : 1 < 10) (m := k)).trans_le
      (Nat.pow_le_pow_right (by decide) len)
    omega
  have good : ∀ d ∈ x.reverse ++ m ++ x, d < 10 := by
    rw [← eq]
    exact fun _ h => Nat.digits_lt_base (by decide) h
  have last : ∀ h : x.reverse ++ m ++ x ≠ [], (x.reverse ++ m ++ x).getLast h ≠ 0 := by
    rw [← eq]
    exact fun _ => Nat.getLast_digit_ne_zero 10 (by omega : k ≠ 0)
  have valid : Nat.digits 10 (Nat.ofDigits 10 x) = x := by
    apply Nat.digits_ofDigits _ (by decide)
    · exact fun d hd => good d (List.mem_append_right _ hd)
    intro h
    have he : x.reverse ++ m ++ x ≠ [] := by simp [hx]
    have hz := last he
    rwa [List.getLast_append_of_ne_nil he h] at hz
  refine ⟨?_, valid, fun c hc => good _ (List.mem_append_left _ (List.mem_append_right _ hc))⟩
  apply Nat.pos_of_ne_zero
  apply (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mp
  rwa [valid]

/-- Reflection of the prefix x with a valid optional central digit is canonical. -/
lemma reflect {u : ℕ} (hu : 0 < u) (m : List ℕ) (hm : m.reverse = m)
    (good : ∀ d ∈ m, d < 10) :
    let x := Nat.digits 10 u
    IsPalindromeIn 10 (Nat.ofDigits 10 (x.reverse ++ m ++ x)) := by
  let x := Nat.digits 10 u
  have hx : x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hu.ne'
  have valid : ∀ d ∈ x, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  change (Nat.digits 10 (Nat.ofDigits 10 (x.reverse ++ m ++ x))).reverse = _
  rw [Nat.digits_ofDigits _ (by decide)]
  · simp [hm, List.reverse_append, List.append_assoc]
  · intro d hd
    simp only [List.mem_append, List.mem_reverse] at hd
    rcases hd with (h | h) | h
    · exact valid _ h
    · exact good _ h
    exact valid _ h
  intro h
  rw [List.getLast_append_of_ne_nil h hx]
  exact Nat.getLast_digit_ne_zero 10 hu.ne'

lemma even_value (u : ℕ) :
    let x := Nat.digits 10 u
    Nat.ofDigits 10 (x.reverse ++ [] ++ x) =
      u * 10 ^ x.length + Nat.ofDigits 10 x.reverse := by
  dsimp only
  rw [List.append_nil, Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_digits]
  ring

lemma odd_value (u c : ℕ) :
    let x := Nat.digits 10 u
    Nat.ofDigits 10 (x.reverse ++ [c] ++ x) =
      (10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse := by
  dsimp only
  rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_append, List.length_reverse,
    Nat.ofDigits_digits, Nat.ofDigits_singleton, List.length_singleton, pow_succ]
  ring

/-- Every decimal palindrome of at least two digits occurs in the enumeration,
including those whose central digit is zero or whose prefix ends in zeros. -/
lemma decimal_iff {k : ℕ} (hk : 10 ≤ k) :
    let w (u c : ℕ) :=
      let x := Nat.digits 10 u
      (if c = 10 then u else 10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse
    IsPalindromeIn 10 k ↔ ∃ u c : ℕ, 0 < u ∧ u ^ 2 ≤ k ∧ c ≤ 10 ∧ k = w u c := by
  let w (u c : ℕ) :=
    let x := Nat.digits 10 u
    (if c = 10 then u else 10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse
  constructor
  · intro hp
    obtain ⟨x, m, hm, eq⟩ := split_palindrome hp
    obtain ⟨hu, hval, hgood⟩ := prefix_digits hk hm eq
    let u := Nat.ofDigits 10 x
    have heq : k = Nat.ofDigits 10 ((Nat.digits 10 u).reverse ++ m ++ Nat.digits 10 u) := by
      rw [show Nat.digits 10 u = x from hval, ← eq, Nat.ofDigits_digits]
    have code : ∃ c ≤ 10, k = w u c := by
      cases m with
      | nil =>
        exact ⟨10, le_rfl, heq.trans (even_value u)⟩
      | cons c t =>
        have hc := hgood c (by simp)
        have ht : t = [] := by simpa using hm
        subst t
        refine ⟨c, hc.le, heq.trans ?_⟩
        dsimp only [w]
        rw [if_neg hc.ne]
        exact odd_value u c
    obtain ⟨c, hc, hv⟩ := code
    refine ⟨u, c, hu, ?_, hc, hv⟩
    rw [hv, sq]
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.mul_le_mul (by split_ifs <;> omega)
      (Nat.lt_base_pow_length_digits (b := 10) (m := u) (by decide)).le
  rintro ⟨u, c, hu, _, hc, heq⟩
  rw [heq]
  by_cases h : c = 10
  · subst c
    have hp := reflect hu [] rfl (by simp)
    dsimp only at hp
    rw [even_value u] at hp
    exact hp
  have hp := reflect hu [c] (by simp) (by simp; omega)
  dsimp only at hp
  rw [odd_value u c] at hp
  dsimp only
  rw [if_neg h]
  exact hp

/-- There are at most eleven candidates per prefix, including both parities. -/
lemma scan_size (n : ℕ) :
    let w (u c : ℕ) :=
      let x := Nat.digits 10 u
      (if c = 10 then u else 10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse
    let W := (Finset.Icc 1 (Nat.sqrt (n ^ 3 - 1))).biUnion fun u =>
      (Finset.range 11).image (w u)
    W.card ≤ Nat.sqrt (n ^ 3 - 1) * 11 := by
  dsimp only
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ 11 ?_)
  · simp [Nat.card_Icc]
  intro u _
  exact Finset.card_image_le.trans (by simp)

/-- For fixed outside decimal digits and target residue, the possible
centers lie in one class modulo n/gcd(n,U). The class contains at most
one decimal digit as soon as this period is at least ten. -/
lemma center_unique {n U R a c d : ℕ} (hn : 0 < n) (hp : 10 ≤ n / n.gcd U)
    (hc : c < 10) (hd : d < 10) (ec : (R + c * U) % n = a)
    (ed : (R + d * U) % n = a) : c = d := by
  have he : R + c * U ≡ R + d * U [MOD n] := ec.trans ed.symm
  have h := Nat.ModEq.cancel_right_div_gcd hn (Nat.ModEq.add_left_cancel' R he)
  exact h.eq_of_lt_of_lt (hc.trans_le hp) (hd.trans_le hp)

/-- Exactness at each candidate, without any exceptional-base assumptions. -/
lemma search_iff {n k : ℕ} (hn : 10 ≤ n) :
    let w (u c : ℕ) :=
      let x := Nat.digits 10 u
      (if c = 10 then u else 10 * u + c) * 10 ^ x.length + Nat.ofDigits 10 x.reverse
    let W := (Finset.Icc 1 (Nat.sqrt (n ^ 3 - 1))).biUnion fun u =>
      (Finset.range 11).image (w u)
    (n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k) ↔
      k ∈ W ∧ n ≤ k ∧ k < n ^ 3 ∧ k % n = k / (if k < n ^ 2 then n else n ^ 2) := by
  constructor
  · rintro ⟨lo, hi, h10, hb⟩
    obtain ⟨u, c, hu, hu2, hc, hv⟩ := (decimal_iff (hn.trans lo)).mp h10
    refine ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu, Nat.le_sqrt.mpr ?_⟩,
      Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), hv.symm⟩⟩,
      lo, hi, (residue_iff (by omega) lo hi).mp hb⟩
    rw [← sq]
    omega
  rintro ⟨mem, lo, hi, he⟩
  obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp hm
  have hu' := (Finset.mem_Icc.mp hu).1
  refine ⟨lo, hi, (decimal_iff (hn.trans lo)).mpr ⟨u, c, hu', ?_,
    Nat.le_of_lt_succ (Finset.mem_range.mp hc), eq.symm⟩,
    (residue_iff (by omega) lo hi).mpr he⟩
  rw [← eq, sq]
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul (by split_ifs <;> omega)
    (Nat.lt_base_pow_length_digits (b := 10) (m := u) (by decide)).le

theorem main : H1 → H2 → OMA.R_oeis_a329254_R1.H2 := by
  intro scan families n hn
  by_cases h : ∃ t : ℕ, let T := 10 ^ (t + 2); n = T + 2 ∨ n = T + 4 ∨ n = 3 * T + 5 ∨ n = 4 * T + 9
  · obtain ⟨t, ht⟩ := h
    obtain ⟨k, lo, hi, h10, hb, _⟩ := families t n ht
    exact ⟨k, (by nlinarith : n ≤ n ^ 2).trans lo, hi, h10, hb⟩
  obtain ⟨k, mem, lo, hi, hr⟩ := scan n hn (fun t ht => h ⟨t, ht⟩)
  exact ⟨k, (search_iff (n := n) (k := k) (by omega)).mpr ⟨mem, lo, hi, hr⟩⟩

end OMA.R_oeis_a329254_R1_H2_R2

