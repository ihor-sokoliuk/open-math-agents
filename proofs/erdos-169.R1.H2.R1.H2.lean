import OMAReductions.R_erdos_169_R1_H2_R1

/-! Each full block of k consecutive positions contains both colors. -/

open Finset

theorem OMA.block_count {k N : ℕ} (c : ℕ → Bool) (hk : 0 < k)
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c (a+i*d) = c a)
    (b : Bool) : N/k ≤ ((range N).filter fun i => c i = b).card := by
  have pick (j : ℕ) (hj : j < N/k) : ∃ t, t < k ∧ c (j*k+t) = b := by
    by_contra! hn
    apply h
    refine ⟨j*k,1,by decide,?_⟩
    intro i hi
    have hle := (Nat.le_div_iff_mul_le hk).mp (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hle
    rw [mul_one]
    have h0 := hn 0 hk
    rw [add_zero] at h0
    have h1 := hn i hi
    have unique : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
    exact ⟨by omega, unique _ _ _ h1 h0⟩
  choose! t ht hc using pick
  rw [← card_range (N/k)]
  apply card_le_card_of_injOn (fun j => j*k+t j)
  · intro j hj
    have hj' := mem_range.mp hj
    have hle := (Nat.le_div_iff_mul_le hk).mp (Nat.succ_le_of_lt hj')
    rw [Nat.succ_mul] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (by change j*k+t j < N; have := ht j hj'; omega), hc j hj'⟩
  · intro i hi j hj he
    have hi' := ht i (mem_range.mp hi)
    have hj' := ht j (mem_range.mp hj)
    change i*k+t i = j*k+t j at he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hh := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hh
      omega
    · exact heq
    · have hh := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hh
      omega

theorem OMA.balance_bound (k N : ℕ) (c : ℕ → Bool) (hk : 0 < k) (hN : k ≤ N)
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c (a+i*d) = c a)
    (b : Bool) : (N : ℝ) ≤ 2*k * (∑ i ∈ range N, if c i = b then (1 : ℝ) else 0) := by
  have hq : 1 ≤ N/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa)
  have hlow := Nat.mul_le_mul_left k hq
  have hup : N ≤ 2*k*(N/k) := by
    have hm := Nat.mod_lt N hk
    have hd := Nat.div_add_mod N k
    rw [mul_assoc]
    omega
  rw [sum_boole]
  exact_mod_cast hup.trans (Nat.mul_le_mul_left (2*k) (OMA.block_count c hk h b))

theorem OMA.solution : OMA.R_erdos_169_R1_H2_R1.H2 := OMA.balance_bound
