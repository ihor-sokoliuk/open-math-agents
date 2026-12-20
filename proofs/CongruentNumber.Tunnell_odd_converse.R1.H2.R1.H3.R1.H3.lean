import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H3_R1

/-! Complementary divisors in the residue class three modulo eight. -/

namespace OMA

open Finset

theorem complementary_sum (m : ℕ) (hm : m % 8 = 3) (f : ℕ → ℤ)
    (hs : ∀ d ∈ m.divisors, f d = f (m/d)) :
    (∑ d ∈ m.divisors, f d) =
      2 * ∑ d ∈ m.divisors with d < m/d, f d := by
  have h0 : m ≠ 0 := by omega
  have hc {d : ℕ} (hd : d ∈ m.divisors) : m/d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), h0⟩
  have hi {d : ℕ} (hd : d ∈ m.divisors) : m/(m/d) = d :=
    Nat.div_div_self (Nat.dvd_of_mem_divisors hd) h0
  have hn {d : ℕ} (hd : d ∈ m.divisors) : d ≠ m/d := by
    intro he
    have hx := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← he] at hx
    have h : (d % 8) * (d % 8) % 8 = 3 := by rw [← Nat.mul_mod, hx, hm]
    have hb : d % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases d % 8 <;> norm_num at h
  have hsplit := sum_filter_add_sum_filter_not m.divisors (fun d => d < m/d) f
  have he : (∑ d ∈ m.divisors with d < m/d, f d) =
      ∑ d ∈ m.divisors with ¬ d < m/d, f d := by
    refine sum_bij' (fun d _ => m/d) (fun d _ => m/d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd, hlt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hc hd, by rw [hi hd]; omega⟩
    · intro d hd
      obtain ⟨hd, hlt⟩ := mem_filter.mp hd
      have := hn hd
      exact mem_filter.mpr ⟨hc hd, by rw [hi hd]; omega⟩
    · exact fun _ h => hi (mem_filter.mp h).1
    · exact fun _ h => hi (mem_filter.mp h).1
    · exact fun _ h => hs _ (mem_filter.mp h).1
  rw [← hsplit, ← he, two_mul]

theorem negative_eight_sieve (m : ℕ) (hm : m % 8 = 3) :
    (2 : ℤ) ∣ (m.divisors.card : ℤ) ∧
    (4 : ℤ) ∣ (∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1)
      - (m.divisors.card : ℤ) := by
  let f : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1 else -1
  have hf (d : ℕ) (hd : d ∈ m.divisors) : f d = f (m/d) := by
    have hx := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have h : (d%8)*((m/d)%8) % 8 = 3 := by rw [← Nat.mul_mod, hx, hm]
    dsimp [f]
    have hb : d % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases d % 8 <;> split_ifs <;> omega
  have ho : (m.divisors.card : ℤ) = ∑ _d ∈ m.divisors, (1 : ℤ) := by simp
  constructor
  · rw [ho, complementary_sum m hm _ (fun _ _ => rfl)]
    exact dvd_mul_right _ _
  · change (4 : ℤ) ∣ (∑ d ∈ m.divisors, f d) - _
    rw [ho, ← sum_sub_distrib, complementary_sum m hm _ (fun d hd => by rw [hf d hd])]
    apply mul_dvd_mul (dvd_refl (2 : ℤ)) (show (2 : ℤ) ∣ _ from ?_)
    apply Finset.dvd_sum
    intro d hd
    dsimp [f]
    split <;> norm_num

end OMA

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H3_R1.H3 :=
  OMA.negative_eight_sieve
