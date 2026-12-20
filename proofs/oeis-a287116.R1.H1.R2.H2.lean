import OMAReductions.R_oeis_a287116_R1_H1_R2

/-!
# Splitting a square divisibility into coprime parameters

Credit: @ihor-sokoliuk

Write v = a g and w/c = t g with g their gcd. The divisibility forces
a to divide g because a and t are coprime. Hence g = ar.
-/

namespace ShiftedPair

lemma normalize {v h : ℕ} (hv : 0 < v) (hh : 0 < h) (sq : v ∣ h^2) :
    ∃ a r t : ℕ, 0 < a ∧ 0 < r ∧ 0 < t ∧ a.Coprime t ∧
      v = r*a^2 ∧ h = r*a*t := by
  obtain ⟨a,t,co,va,ht⟩ := Nat.exists_coprime v h
  have hg := Nat.gcd_pos_of_pos_left h hv
  have ha : 0 < a := (Nat.mul_pos_iff_of_pos_right hg).mp (va ▸ hv)
  have hp : 0 < t := (Nat.mul_pos_iff_of_pos_right hg).mp (ht ▸ hh)
  have div : a ∣ t^2 * v.gcd h := by
    apply (Nat.mul_dvd_mul_iff_right hg).mp
    rw [← va, mul_assoc,← pow_two,← mul_pow,← ht]
    exact sq
  obtain ⟨r,gr⟩ := (co.pow_right 2).dvd_of_dvd_mul_left div
  have hr : 0 < r := by
    by_contra! z
    rw [show r = 0 by omega, mul_zero] at gr
    omega
  refine ⟨a,r,t,ha,hr,hp,co,?_,?_⟩
  · calc
      v = a*(a*r) := va.trans (by rw [gr])
      _ = _ := by ring
  · calc
      h = t*(a*r) := ht.trans (by rw [gr])
      _ = _ := by ring

end ShiftedPair

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R2.H2 := by
  intro c v w hc hv hw
  constructor
  · intro sq
    have div : c ∣ w := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ((dvd_mul_right _ v).trans sq)
    obtain ⟨h,rfl⟩ := div
    have hh := (Nat.mul_pos_iff_of_pos_left hc).mp hw
    rw [mul_pow, Nat.mul_dvd_mul_iff_left (by positivity : 0 < c^2)] at sq
    obtain ⟨a,r,t,ha,hr,ht,co,va,he⟩ := ShiftedPair.normalize hv hh sq
    exact ⟨a,r,t,ha,hr,ht,co,va,by rw [he]; ring⟩
  · rintro ⟨a,r,t,_,_,_,_,rfl,rfl⟩
    exact ⟨r*t^2, by ring⟩

