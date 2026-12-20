import OMAReductions.R_oeis_a091508_R2_H2_R1

-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a091508_R2_H2_R1
open OMA.S_oeis_a091508

/-- The bounded divisor, including 1 at an addition, is unchanged under
intersection with the fixed modulus. -/
theorem truncate_small {d : ℕ} (hd : 0<d) (small : d≤5) : Nat.gcd d 60=d := by
  interval_cases d <;> decide

/-- Whenever no genuine diagonal crossing occurs, the small-modulus
iteration agrees pointwise. Conversely it follows the true trajectory for
as long as it encounters only divisors at most five. -/
theorem exact_escape : H2 := by
  intro n j time strip u
  have step (i : ℕ) (eq : u i=b n (j+i)) (bound : Nat.gcd (j+2+i) (u i)≤5) :
      u (i+1)=b n (j+(i+1)) := by
    change (if Nat.gcd (Nat.gcd (j+2+i) (u i)) 60=1 then u i+(j+2+i)
      else u i/Nat.gcd (Nat.gcd (j+2+i) (u i)) 60) = b n (j+i+1)
    have pos : 0<Nat.gcd (j+2+i) (u i) := Nat.gcd_pos_of_pos_left _ (by omega)
    simp only [truncate_small pos bound]
    simp only [eq,show j+2+i=j+i+2 by omega]
    rw [b]
  constructor
  · intro hit
    by_contra fail
    have above (a : ℕ) (ha : j≤a) : a+1<b n a := by
      by_contra! no; exact fail ⟨a,ha,no⟩
    have bound (i : ℕ) : Nat.gcd (j+2+i) (b n (j+i))≤5 := by
      simpa only [show j+2+i=j+i+2 by omega] using tail_divisors n i j time strip above
    have aligned (i : ℕ) : u i=b n (j+i) := by
      induction i with
      | zero => rfl
      | succ i ih => exact step i ih (ih ▸ bound i)
    obtain ⟨i,cross|big⟩ := hit
    · rw [aligned] at cross
      have high := above (j+i) (by omega); omega
    · rw [aligned] at big
      have low := bound i; omega
  · rintro ⟨k,hk,cross⟩
    by_contra fail
    have safe (i : ℕ) : j+1+i<u i ∧ Nat.gcd (j+2+i) (u i)≤5 := by
      constructor
      · by_contra! no; exact fail ⟨i,Or.inl no⟩
      · by_contra! no; exact fail ⟨i,Or.inr no⟩
    have aligned (i : ℕ) : u i=b n (j+i) := by
      induction i with
      | zero => rfl
      | succ i ih => exact step i ih (safe i).2
    have high := (safe (k-j)).1
    rw [aligned,show j+(k-j)=k by omega] at high
    omega

/-- Reachable example of why the large-divisor exit occurs in the
statement. At actual time 90 the true rule next divides by 7, while
the truncated gcd is 1 and would add 91. -/
theorem reachable_mismatch :
    Nat.gcd 90 (b 3 88)=2 ∧ b 3 89=119 ∧ 90<b 3 89 ∧ b 3 89+18≤3*90 ∧
    Nat.gcd 91 (b 3 89)=7 ∧ Nat.gcd (Nat.gcd 91 (b 3 89)) 60=1 ∧
    b 3 90=17 ∧ b 3 89+91=210 := by decide +kernel

end OMA.R_oeis_a091508_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a091508_R2_H2_R1.H2 :=
  OMA.R_oeis_a091508_R2_H2_R1.exact_escape
