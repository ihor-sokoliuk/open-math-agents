import OMAReductions.R_Erdos849_erdos_849_R1_H1_R2

/-!
Credit: @ihor-sokoliuk
Factorial cancellation gives the product test. Integer comparisons of
successive binomial ratios give strictly ordered disjoint secants.
-/

namespace BinomialGaps

lemma product_test {m n u v : ℕ} (hm : u ≤ m) (hn : m ≤ n) (hv : v ≤ u) :
    n.choose v = m.choose u ↔
      (m+1).ascFactorial (n-m) * u.descFactorial (u-v) =
        (m-u+1).ascFactorial (n-m+(u-v)) := by
  let L := (m+1).ascFactorial (n-m) * u.descFactorial (u-v)
  let R := (m-u+1).ascFactorial (n-m+(u-v))
  have h : n.choose v * R = m.choose u * L := by
    apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos v) (Nat.factorial_pos (m-u)))
    calc
      _ = n.choose v * v.factorial * ((m-u).factorial * R) := by ring
      _ = n.factorial := by
        unfold R
        rw [Nat.factorial_mul_ascFactorial, show m-u+(n-m+(u-v)) = n-v by omega,
          Nat.choose_mul_factorial_mul_factorial (show v ≤ n by omega)]
      _ = m.factorial * (m+1).ascFactorial (n-m) := by
        rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hn]
      _ = m.choose u * (v.factorial * u.descFactorial (u-v)) * (m-u).factorial *
          (m+1).ascFactorial (n-m) := by
        have hv' := Nat.factorial_mul_descFactorial (show u-v ≤ u by omega)
        rw [show u-(u-v)=v by omega] at hv'
        rw [hv', Nat.choose_mul_factorial_mul_factorial hm]
      _ = _ := by unfold L; ring
  change n.choose v = m.choose u ↔ L = R
  constructor
  · intro he
    rw [he] at h
    exact Nat.mul_left_cancel (Nat.choose_pos hm) h.symm
  · intro he
    rw [he] at h
    exact Nat.mul_right_cancel (Nat.ascFactorial_pos _ _) h

lemma transport {f : ℕ → ℕ} {a b i j : ℕ} (hij : i < j) (ha : 0 < a)
    (h : ∀ t, i ≤ t → t < j → f t * a < f (t+1) * b) :
    f i * a ^ (j-i) < f j * b ^ (j-i) := by
  induction j, hij using Nat.le_induction with
  | base => simpa using h i le_rfl (Nat.lt_succ_self _)
  | succ j hj ih =>
    have prev := ih (fun t hi ht => h t hi (by omega))
    rw [show j+1-i = j-i+1 by omega, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right prev ha).trans_le ?_
    rw [mul_right_comm, mul_right_comm (f (j+1))]
    exact Nat.mul_le_mul_right _ (h j (by omega) (by omega)).le

lemma reverse_transport {f : ℕ → ℕ} {a b i j : ℕ} (hij : i < j) (ha : 0 < a)
    (h : ∀ t, i ≤ t → t < j → f (t+1) * a < f t * b) :
    f j * a ^ (j-i) < f i * b ^ (j-i) := by
  have hh := transport (f := fun t => f (j-t)) (b := b) (show 0 < j-i by omega) ha (by
    intro t _ ht
    have := h (j-(t+1)) (by omega) (by omega)
    rw [show j-(t+1)+1 = j-t by omega] at this
    exact this)
  simpa only [Nat.sub_zero, Nat.sub_sub_self hij.le] using hh

lemma compare_step {x y p q a b : ℕ} (hx : 0 < x) (he : x*p = y*q)
    (h : a*q < b*p) : x*a < y*b := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
  rw [mul_assoc, mul_right_comm y, ← he, mul_assoc, mul_comm p b]
  exact Nat.mul_lt_mul_of_pos_left h hx

lemma cancel_pair {x y A B C D : ℕ}
    (h : x*A < y*B) (h' : y*C < x*D) : A*C < B*D := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (x*y))
  calc
    _ = (x*A)*(y*C) := by ring
    _ < (y*B)*(x*D) := Nat.mul_lt_mul_of_lt_of_lt h h'
    _ = _ := by ring

lemma power_order {a b d D : ℕ} (hab : b ≤ a) (h : a ^ d * b ^ D < b ^ d * a ^ D) :
    d < D := by
  by_contra! h'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h'
  apply h.not_ge
  rw [pow_add, pow_add]
  calc
    _ = a ^ D * b ^ D * b ^ s := by ring
    _ ≤ a ^ D * b ^ D * a ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = _ := by ring

lemma slope_arithmetic {a b c d e D E : ℕ} (hab : b ≤ a) (he : 0 < e) (hE : 0 < E)
    (h : a ^ d * c ^ e < b ^ d * b ^ e) (h' : b ^ D * b ^ E < a ^ D * c ^ E) :
    d * E < D * e := by
  have h1 := Nat.pow_lt_pow_left h hE.ne'
  have h2 := Nat.pow_lt_pow_left h' he.ne'
  simp only [mul_pow, ← pow_mul] at h1 h2
  rw [mul_comm E e] at h2
  rw [mul_comm (a ^ _), mul_comm (b ^ _)] at h1
  rw [mul_comm (a ^ _), mul_comm (b ^ _)] at h2
  exact power_order hab (cancel_pair h1 h2)

/-- The reference ratios are n/(n-v) and (n-v)/v. All comparisons
are cross-multiplied before multiplying down a row or column. -/
lemma secants {m n p q u v x y : ℕ} (hm : m < n) (hn : n ≤ p) (hp : p < q)
    (hu : v < u) (hv : x ≤ v) (hx : y < x) (hum : u ≤ m)
    (h₁ : m.choose u = n.choose v) (h₂ : p.choose x = q.choose y) :
    (n-m) * (x-y) < (q-p) * (u-v) := by
  have ha : 0 < n := by omega
  have hb : 0 < n-v := by omega
  have hc : 0 < v := by omega
  have rowL : m.choose u * n ^ (n-m) < n.choose u * (n-v) ^ (n-m) := by
    refine transport (f := fun i => i.choose u) hm ha ?_
    intro i hi hi'
    apply compare_step (Nat.choose_pos (hum.trans hi)) (Nat.choose_mul_succ_eq i u)
    have hl := Nat.mul_lt_mul_of_pos_left hu ha
    have hr := Nat.mul_le_mul_right v (show i+1 ≤ n by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    have hs := Nat.mul_lt_mul_of_pos_left (show v < n by omega) (show 0 < i+1 by omega)
    rw [mul_comm n (i+1), mul_comm v (i+1)]
    omega
  have colL : n.choose u * v ^ (u-v) < n.choose v * (n-v) ^ (u-v) := by
    refine reverse_transport (f := fun i => n.choose i) hu hc ?_
    intro i hi hi'
    apply compare_step (Nat.choose_pos (by omega)) (Nat.choose_succ_right_eq n i)
    calc
      _ ≤ v * (n-v) := Nat.mul_le_mul_left _ (by omega)
      _ < (i+1) * (n-v) := Nat.mul_lt_mul_of_pos_right (by omega) hb
      _ = _ := mul_comm _ _
  have rowR : q.choose y * (n-v) ^ (q-p) < p.choose y * n ^ (q-p) := by
    refine reverse_transport (f := fun i => i.choose y) hp hb ?_
    intro i hi hi'
    apply compare_step (Nat.choose_pos (by omega)) (Nat.choose_mul_succ_eq i y).symm
    have hl := Nat.mul_lt_mul_of_pos_left (show y < v by omega) ha
    have hr := Nat.mul_le_mul_right v (show n ≤ i+1 by omega)
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
    have hs := Nat.mul_lt_mul_of_pos_left (show y < i+1 by omega) ha
    rw [mul_comm v (i+1)]
    omega
  have colR : p.choose y * (n-v) ^ (x-y) < p.choose x * v ^ (x-y) := by
    refine transport (f := fun i => p.choose i) hx hb ?_
    intro i hi hi'
    apply compare_step (Nat.choose_pos (by omega)) (Nat.choose_succ_right_eq p i).symm
    calc
      _ ≤ (n-v) * v := Nat.mul_le_mul_left _ (by omega)
      _ < (p-i) * v := Nat.mul_lt_mul_of_pos_right (by omega) hc
      _ = _ := mul_comm _ _
  rw [h₁] at rowL
  rw [h₂] at colR
  exact slope_arithmetic (Nat.sub_le _ _) (by omega) (by omega)
    (cancel_pair rowL colL) (cancel_pair rowR colR)

end BinomialGaps

open BinomialGaps

theorem OMA.solution : OMA.R_Erdos849_erdos_849_R1_H1_R2.H2 := by
  intro t n k ht hvalid hs
  have hbase (i : ℕ) (hi : i < t) : n 0 ≤ n i ∧ k i ≤ k 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(hs 0 i h hi).1.le, (hs 0 i h hi).2.le⟩
  have hk : k 0 ≤ n 0 := by have := hvalid 0 ht; omega
  constructor
  · intro h
    refine ⟨fun i hi => (product_test hk (hbase i hi).1 (hbase i hi).2).mp (h i hi), ?_⟩
    intro i j p q hij hjp hpq hq
    have hj : j < t := by omega
    have hp : p < t := by omega
    have hmid : n j ≤ n p ∧ k p ≤ k j := by
      rcases hjp.eq_or_lt with he | hl
      · subst p; exact ⟨le_rfl, le_rfl⟩
      exact ⟨(hs j p hl hp).1.le, (hs j p hl hp).2.le⟩
    have hi := hij.trans hj
    have ha := hs i j hij hj
    have hb := hs p q hpq hq
    exact secants ha.1 hmid.1 hb.1 ha.2 hmid.2 hb.2
      (by have := hvalid i hi; omega) ((h i hi).trans (h j hj).symm)
      ((h p hp).trans (h q hq).symm)
  · rintro ⟨he, _⟩ i hi
    exact (product_test hk (hbase i hi).1 (hbase i hi).2).mpr (he i hi)

