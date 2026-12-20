import OMAReductions.R_Erdos1049_erdos_1049_R1

/-!
# Denominator growth for the square truncations in Erdős problem 1049

In lowest terms t = a/b with a>b>1. Write L_n for the rational Clausen truncation,
D_n for its reduced denominator, and E_n for its rational upper error. The new
denominator obstruction is D_n(F-L_n) ≥ b^n from n ≥ 2a+1. For a candidate
denominator d this moves the first admissible integer numerator up to
ceil(d L_n + d b^n/D_n). H1 is the outstanding uniform rational-arithmetic test.
H2 is proved in a companion. Its proof also establishes that a^(n²) is the
exact factor of D_n supported on primes dividing a. The companion proves
that if the denominator-d grid is missed then the test eventually succeeds.

Credit: @ihor-sokoliuk. The Clausen expansion and geometric upper bound were
previously reported by @i-qedaudit in problem note 1343835. The denominator
growth argument, the shifted test and the comparison example here are distinct.
-/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R2

def H1 : Prop := ∀ a b : ℕ, 1 < b → b < a → a.Coprime b → ∀ d : ℕ, 0 < d →
  ∃ n : ℕ, 2*a+1 ≤ n ∧
  let S : ℚ := ∑ j ∈ Finset.range n, ((b:ℚ)^((j+1)^2)*(a^(j+1)+b^(j+1))) /
    ((a:ℚ)^((j+1)^2)*(a^(j+1)-b^(j+1)))
  let r : ℚ := (b:ℚ)/a
  let E : ℚ := r^((n+1)^2)/(1-r^(n+1))^2
  (d:ℚ)*(S+E) < (⌈(d:ℚ)*S+(d:ℚ)*b^n/S.den⌉ : ℤ)

/-- Checked error bounds on both ordinary and denominator-cleared scales. -/
def H2 : Prop := ∀ a b : ℕ, 1 < b → b < a → a.Coprime b → ∀ n : ℕ, 2*a+1 ≤ n →
  let S : ℚ := ∑ j ∈ Finset.range n, ((b:ℚ)^((j+1)^2)*(a^(j+1)+b^(j+1))) /
    ((a:ℚ)^((j+1)^2)*(a^(j+1)-b^(j+1)))
  let r : ℚ := (b:ℚ)/a
  let E : ℚ := r^((n+1)^2)/(1-r^(n+1))^2
  let F : ℝ := ∑' j : ℕ+, 1 / (((a:ℝ)/b)^(j:ℕ)-1)
  (b:ℝ)^n ≤ S.den*(F-(S:ℝ)) ∧ F-(S:ℝ) ≤ (E:ℝ)

theorem detector_sound  {b n d : ℕ} {x E : ℚ} {F : ℝ} (hd : 0 < d)
    (bound : (b:ℝ)^n ≤ x.den*(F-(x : ℝ)) ∧
      F-(x : ℝ) ≤ (E : ℝ))
    (test : (d:ℚ)*(x + E) < (⌈(d:ℚ)*x+(d:ℚ)*b^n/x.den⌉ : ℤ))
    (z : ℤ) : F ≠ (z:ℝ)/d := by
  intro eqn
  have lo := bound.1
  have hi := bound.2
  change (b:ℝ)^n ≤ x.den *(F-(x:ℝ)) at lo
  change F-(x:ℝ) ≤ (E : ℝ) at hi
  have dd : (0:ℝ)<d := by exact_mod_cast hd
  have den : (0:ℝ)<x.den := by exact_mod_cast x.den_pos
  have lo' : (b:ℝ)^n/x.den ≤ F-(x:ℝ) :=
    (div_le_iff₀ den).mpr (by linarith)
  have id : (d:ℝ)*F=z := by rw [eqn]; field_simp
  have low : (d:ℝ)*(x:ℝ)+(d:ℝ)*b^n/x.den ≤ z := by
    rw [mul_div_assoc,←id]; nlinarith [mul_le_mul_of_nonneg_left lo' dd.le]
  have first : (⌈(d:ℚ)*x+(d:ℚ)*b^n/x.den⌉ : ℤ) ≤ z := by
    apply Int.ceil_le.mpr
    change (d:ℚ)*x+(d:ℚ)*b^n/x.den ≤ (z:ℚ)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast; exact low
  have high : (z:ℝ) ≤ d*((x:ℝ)+(E : ℝ)) := by
    rw [←id]; exact mul_le_mul_of_nonneg_left (by linarith) dd.le
  have high' : (z:ℚ) ≤ d*(x+ E) := by exact_mod_cast high
  exact (not_lt_of_ge (le_trans (by exact_mod_cast first) high')) test


theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1.H2 := by
  intro arithmetic estimate t ht nonint
  have den : 0<t.den := t.den_pos
  have numpos : 0≤t.num := Rat.num_nonneg.mpr (by linarith)
  have numcast : (t.num.natAbs : ℤ)=t.num := by simp [abs_of_nonneg numpos]
  have repr : (t.num.natAbs:ℚ)/t.den=t := by
    have nc : (t.num.natAbs:ℚ) = t.num := by
      simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℚ) numcast
    rw [nc,Rat.num_div_den]
  have hb : 1<t.den := by
    by_contra! h
    have one : t.den=1 := by omega
    apply nonint t.num
    simpa [one] using (Rat.num_div_den t).symm
  have hab : t.den<t.num.natAbs := by
    rw [←repr] at ht
    exact_mod_cast (one_lt_div (by exact_mod_cast den : (0:ℚ)<t.den)).mp ht
  have cop := t.reduced
  let F : ℝ := ∑' j : ℕ+, 1/(((t.num.natAbs:ℝ)/t.den)^(j:ℕ)-1)
  have target : Irrational F := by
    rintro ⟨q,hq⟩
    obtain ⟨n,hn,test⟩ := arithmetic _ _ hb hab cop q.den q.den_pos
    apply detector_sound q.den_pos (estimate _ _ hb hab cop n hn) test q.num
    exact hq.symm.trans (Rat.cast_def q)
  have realRep : (t.num.natAbs:ℝ)/t.den=(t:ℝ) := by
    have h := congrArg ((↑) : ℚ → ℝ) repr
    push_cast at h; exact h
  simpa only [F,realRep] using target

end OMA.R_Erdos1049_erdos_1049_R1_H2_R2
