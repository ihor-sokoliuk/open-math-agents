import OMAReductions.R_oeis_a329254_R1_H2_R2

/-!
# Four decimal families of three-digit palindromes

Credit: @ihor-sokoliuk

For T=10^(t+2) reflect a two-digit prefix across t zeros, two equal
digits and another t zeros. The coefficients are chosen so the two
outside base-n digits agree and differ from the middle digit.
-/

open OMA.S_oeis_a329254

namespace PalindromeSearch

lemma framed (a b c t : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : b < 10) (hc : c < 10) :
    let T := 10 ^ (t + 2)
    IsPalindromeIn 10 ((10*a+b) * T^2 + 11*c*T + (10*b+a)) := by
  let z := List.replicate t (0 : ℕ)
  let w := [a,b] ++ z ++ [c,c] ++ z ++ [b,a]
  have valid : ∀ d ∈ w, d < 10 := by
    intro d hd
    simp [w, z, List.mem_replicate] at hd
    omega
  have last : ∀ h : w ≠ [], w.getLast h ≠ 0 := by
    intro h
    dsimp only [w]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    simpa using ha.ne'
  have value : Nat.ofDigits 10 w =
      (10*a+b) * (10 ^ (t + 2))^2 + 11*c*10 ^ (t + 2) + (10*b+a) := by
    dsimp only [w, z]
    simp only [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, Nat.ofDigits_cons,
      Nat.ofDigits_nil, pow_add]
    ring
  unfold IsPalindromeIn
  dsimp only
  rw [← value, Nat.digits_ofDigits _ (by decide) w valid last]
  simp [w, z, List.reverse_append, List.append_assoc]

lemma triple {n a b k : ℕ} (hn : 1 < n) (ha : 0 < a) (ha' : a < n)
    (hb : b < n) (hne : b ≠ a) (he : k = a * n ^ 2 + b * n + a)
    (h10 : IsPalindromeIn 10 k) :
    ∃ k : ℕ, n ^ 2 ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k ∧
      (k / n) % n ≠ k % n := by
  have he' : k = (a * n + b) * n + a := by rw [he]; ring
  have lt : a * n + b < n ^ 2 := by
    have h := Nat.mul_le_mul_right n (show a+1 ≤ n from ha')
    nlinarith
  have hk : k < n ^ 3 := by
    have h := Nat.mul_le_mul_right n (show a * n + b + 1 ≤ n ^ 2 from lt)
    rw [he']
    nlinarith
  have hdiv : k / n = a * n + b := by
    apply Nat.div_eq_of_lt_le
    · omega
    rw [add_mul, one_mul]
    omega
  have rem : k % n = a := by
    rw [he', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha']
  refine ⟨k, ?_, hk, h10, ?_, ?_⟩
  · rw [he]
    have h : n ^ 2 ≤ a * n ^ 2 := Nat.le_mul_of_pos_left _ ha
    omega
  · have hval : k = Nat.ofDigits n [a,b,a] := by
      rw [he]
      simp [Nat.ofDigits_cons]
      ring
    unfold IsPalindromeIn
    rw [hval, Nat.digits_ofDigits _ hn]
    · rfl
    · simp [ha', hb]
    · simpa using ha.ne'
  rw [hdiv, rem, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  exact hne

end PalindromeSearch

theorem OMA.solution : OMA.R_oeis_a329254_R1_H2_R2.H2 := by
  intro t n
  let T := 10 ^ (t + 2)
  have ht : 100 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show 2 ≤ t + 2 by omega)
  change (n = T + 2 ∨ n = T + 4 ∨ n = 3 * T + 5 ∨ n = 4 * T + 9) → _
  rintro (rfl | rfl | rfl | rfl)
  · have h := PalindromeSearch.framed 1 6 5 t (by decide) (by decide) (by decide) (by decide)
    change IsPalindromeIn 10 (16 * T ^ 2 + 55 * T + 61) at h
    refine PalindromeSearch.triple (a := 15) (b := T - 7) (by omega) (by decide)
      (by omega) (by omega) (by omega) ?_ h
    have hx := Nat.sub_add_cancel (by omega : 7 ≤ T)
    nlinarith [congrArg (fun x => x * T) hx]
  · have h := PalindromeSearch.framed 1 8 8 t (by decide) (by decide) (by decide) (by decide)
    change IsPalindromeIn 10 (18 * T ^ 2 + 88 * T + 81) at h
    refine PalindromeSearch.triple (a := 17) (b := T - 52) (by omega) (by decide)
      (by omega) (by omega) (by omega) ?_ h
    have hx := Nat.sub_add_cancel (by omega : 52 ≤ T)
    nlinarith [congrArg (fun x => x * T) hx]
  · have h := PalindromeSearch.framed 1 5 5 t (by decide) (by decide) (by decide) (by decide)
    change IsPalindromeIn 10 (15 * T ^ 2 + 55 * T + 51) at h
    exact PalindromeSearch.triple (a := 1) (b := 2 * T + 5) (by omega) (by decide)
      (by omega) (by omega) (by omega) (by ring) h
  · have h := PalindromeSearch.framed 2 8 9 t (by decide) (by decide) (by decide) (by decide)
    change IsPalindromeIn 10 (28 * T ^ 2 + 99 * T + 82) at h
    exact PalindromeSearch.triple (a := 1) (b := 3 * T) (by omega) (by decide)
      (by omega) (by omega) (by omega) (by ring) h

