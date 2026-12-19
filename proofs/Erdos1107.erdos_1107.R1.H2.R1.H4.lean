import OMAReductions.R_Erdos1107_erdos_1107_R1_H2_R1

/-!
# Bounding all exceptional multipliers by one divisor set

Above the prime threshold P no prime can divide an exception.
Choose a common successful exponent K at all primes below P.
Every prime power dividing an exception then divides (P!)^K.

Credit: @ihor-sokoliuk
-/

open Filter

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_R1_H2_R1.H4 := by
  intro W hup hlarge hpower
  obtain ⟨P,hP⟩ := eventually_atTop.mp hlarge
  have hcommon : ∀ᶠ K : ℕ in atTop, ∀ p ∈ Finset.range P, p.Prime → W (p^K) := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : p.Prime
    · obtain ⟨k,hk⟩ := hpower p hp
      filter_upwards [eventually_ge_atTop k] with K hK
      exact fun _ => hup _ _ (pow_dvd_pow p hK) hk
    · exact Eventually.of_forall fun _ h => (hp h).elim
  obtain ⟨K,hK⟩ := hcommon.exists
  refine ⟨P.factorial^K, pow_pos (Nat.factorial_pos P) _, ?_⟩
  intro a ha
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hd
  by_cases hj : j = 0
  · simp [hj]
  have hlt : p < P := by
    by_contra! h
    exact ha (hup p a ((dvd_pow_self p hj).trans hd) (hP p h hp))
  have hjK : j < K := by
    by_contra! h
    exact ha (hup (p^K) a ((pow_dvd_pow p h).trans hd)
      (hK p (Finset.mem_range.mpr hlt) hp))
  exact (pow_dvd_pow p hjK.le).trans
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hlt.le) K)
