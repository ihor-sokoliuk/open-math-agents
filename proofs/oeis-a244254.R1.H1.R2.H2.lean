import OMAReductions.R_oeis_a244254_R1_H1_R2

/-!
# A factorization bound for rough integers

Credit: @ihor-sokoliuk
-/

namespace CubeRough

lemma factor_pair (n z : ℕ) (hn : 2 ≤ n) (hlt : n < z^3)
    (hr : ∀ p : ℕ, Nat.Prime p → p ∣ n → z ≤ p) (h : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ p ≤ q ∧ q < z^2 ∧ n = p*q := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hz := hr p hp hd
  obtain ⟨q,hq⟩ := hd
  have hqpos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ (by omega : 0 < n) : 0 < p*q)
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [mul_one] at hq
    exact h (hq.symm ▸ hp)
  have hqdiv : q ∣ n := hq.symm ▸ dvd_mul_left q p
  have hu : q < z^2 := by
    by_contra! he
    have hv := Nat.mul_le_mul hz he
    rw [← hq,mul_comm z,← pow_succ] at hv
    exact hlt.not_ge hv
  have pr : q.Prime := by
    by_contra hnp
    have hd' := hr q.minFac (Nat.minFac_prime hq1) ((Nat.minFac_dvd q).trans hqdiv)
    exact hu.not_ge ((Nat.pow_le_pow_left hd' 2).trans (Nat.minFac_sq_le_self hqpos hnp))
  exact ⟨p,q,hp,pr,hz,Nat.minFac_le_of_dvd pr.two_le hqdiv,hu,hq⟩

end CubeRough

theorem OMA.solution : OMA.R_oeis_a244254_R1_H1_R2.H2 := by
  intro n z hn hlt hr
  exact or_iff_not_imp_left.mpr (CubeRough.factor_pair n z hn hlt hr)

