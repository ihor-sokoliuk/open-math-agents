import OMAReductions.R_mo_211315_R1_H3_R2

/-!
Credit: @ihor-sokoliuk. A last-bin fraction with denominator below 3D
has numerator exactly two below the denominator when D ≥ 5. Check the
two short ranges by small explicit divisors, without primality tests for
all the numbers in these ranges. The right-end twin-prime observation is
also used in the independent forward-neighbor approach in PR #327361.
-/

namespace OMA.LastBin

lemma small_factor {q d : ℕ} (hq : 1000 < q) (prime : q.Prime) (other : (q-2).Prime)
    (lo : 2 ≤ d) (hi : d ≤ 233) (hit : q % d = 0 ∨ (q-2) % d = 0) : False := by
  rcases hit with h | h
  · have := prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  · have := other.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega

lemma no_pair (a len : ℕ) (large : 1000 < a)
    (check : ∀ i : Fin len, ([2,3,5,7,11,13,17,23,29,31,41,43,59,61,109,139,233] : List ℕ).any
      (fun d => decide (2 ≤ d ∧ d ≤ 233 ∧
        ((a+i.val)%d = 0 ∨ (a+i.val-2)%d = 0))) = true)
    (q : ℕ) (start : a ≤ q) (stop : q < a+len) (hp : q.Prime) (hm : (q-2).Prime) :
    False := by
  obtain ⟨d, _, hit⟩ := List.any_eq_true.mp (check ⟨q-a, by omega⟩)
  simp only [decide_eq_true_eq, Nat.add_sub_of_le start] at hit
  exact small_factor (by omega : 1000 < q) hp hm hit.1 hit.2.1 hit.2.2

lemma pair {D p q : ℕ} (hd : 5 ≤ D) (small : q < 3*D)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q) (last : (D-1)*q ≤ D*p) :
    2*D ≤ q ∧ (q-2).Prime := by
  have aux : D*(q-p) ≤ q := by
    rw [Nat.mul_sub]
    rw [Nat.sub_mul, one_mul] at last
    omega
  have lo : D ≤ q := by
    have := Nat.mul_le_mul_left D (show 1 ≤ q-p by omega)
    omega
  have gap : q-p = 2 := by
    have h : q-p < 3 := Nat.lt_of_mul_lt_mul_left
      (show D*(q-p) < D*3 by omega)
    rcases hp.eq_two_or_odd with he | he <;>
      rcases hq.eq_two_or_odd with hf | hf <;> omega
  rw [gap] at aux
  exact ⟨by omega, by rwa [show q-2 = p by omega]⟩

end OMA.LastBin

theorem OMA.solution : OMA.R_mo_211315_R1_H3_R2.H1 := by
  intro D Q cases p q hp hq lt last
  by_contra! short
  obtain ⟨lo, twin⟩ := OMA.LastBin.pair (by omega : 5 ≤ D) (by omega) hp hq lt last
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact OMA.LastBin.no_pair 2000000 83 (by decide) (by decide +kernel) q lo short hq twin
  · exact OMA.LastBin.no_pair 20000000 161 (by decide) (by decide +kernel) q lo short hq twin
