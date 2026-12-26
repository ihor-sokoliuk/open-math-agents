import OMAReductions.R_wpc_four_prime_squares_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Four prime squares at 220 modulo 240 via a binary convolution

The progression and the prime cutoff are from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-four-prime-squares.R1.H2.R1.lean

All sums count ordered tuples, including repetitions. The lift 50 is
paired with the lift 170. The term with first sum exactly 50 gets
double weight, since it consists of two fives.
-/

namespace OMA.R_wpc_four_prime_squares_R1_H2_R1_H1_R1

open Finset

/-- An exact coefficient identity, even after restricting the primes
to an arbitrary finite set. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) → ∀ m : ℕ,
    let B := fun t : ℕ => ∑ p ∈ P, ∑ q ∈ P, if p^2 + q^2 = t then 1 else 0
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P,
      if p^2 + q^2 + r^2 + s^2 = 240*m+220 then 1 else 0) =
    3 * ∑ k ∈ range (m+1), (if k = 0 then 2 else 1) *
      B (240*k+50) * B (240*(m-k)+170)

/-- Eventual positivity of the convolution. Its support is independent
of the double weight at zero. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    let P := (range (240*m+221)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
    let B := fun t : ℕ => ∑ p ∈ P, ∑ q ∈ P, if p^2 + q^2 = t then 1 else 0
    0 < ∑ k ∈ range (m+1), B (240*k+50) * B (240*(m-k)+170)

/-- For primes at least five, one of three residues modulo 120
occurs. The middle residue forces the actual square 25. The mod-24
calculation follows the ancestor
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-four-prime-squares.R1.lean
-/
theorem square_cases {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    25 ≤ p^2 ∧ (p^2 = 25 ∨ p^2 % 120 = 1 ∨ p^2 % 120 = 49) := by
  refine ⟨by nlinarith, ?_⟩
  by_cases h : p = 5
  · exact Or.inl (by rw [h]; decide)
  have h2 : p % 2 ≠ 0 := by
    intro hz
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hz) with h'|h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro hz
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz) with h'|h' <;> omega
  have h₅ : p % 5 ≠ 0 := by
    intro hz
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hz) with h'|h' <;> omega
  have h24 : p^2 % 24 = 1 := by
    rw [Nat.pow_mod]
    have lt : p % 24 < 24 := Nat.mod_lt _ (by decide)
    have c : (p % 24) % 2 ≠ 0 ∧ (p % 24) % 3 ≠ 0 := by omega
    generalize p % 24 = r at lt c ⊢
    interval_cases r <;> omega
  have hrs : p^2 % 5 = 1 ∨ p^2 % 5 = 4 := by
    rw [Nat.pow_mod]
    have lt : p % 5 < 5 := Nat.mod_lt _ (by decide)
    generalize p % 5 = r at lt h₅ ⊢
    interval_cases r <;> omega
  omega

/-- In a complementary pairing only the lift 50 is counted. The
exceptional pair of fives contributes two. -/
theorem lifts (a b : ℕ) (h : (a+b) % 240 = 220) :
    let W := fun t : ℕ => if t % 240 = 50 then (if t = 50 then 2 else 1) else 0
    W a + W b = if a % 120 = 50 then (if a = 50 ∨ b = 50 then 2 else 1) else 0 := by
  intro W
  unfold W
  split_ifs <;> omega

/-- Classify the three pairings by residues. -/
theorem class_sum (x y z w : ℕ)
    (hx : x = 25 ∨ x = 1 ∨ x = 49) (hy : y = 25 ∨ y = 1 ∨ y = 49)
    (hz : z = 25 ∨ z = 1 ∨ z = 49) (hw : w = 25 ∨ w = 1 ∨ w = 49)
    (he : x+y+z+w = 100) (hne : ¬(x=25 ∧ y=25 ∧ z=25 ∧ w=25)) :
    let C := fun a b c d : ℕ => if a+b = 50 then
      (if (a=25 ∧ b=25) ∨ (c=25 ∧ d=25) then 2 else 1) else 0
    C x y z w + C x z y w + C x w y z = 2 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | decide | omega

theorem six_pairs (x y z w : ℕ)
    (hx : 25 ≤ x ∧ (x = 25 ∨ x % 120 = 1 ∨ x % 120 = 49))
    (hy : 25 ≤ y ∧ (y = 25 ∨ y % 120 = 1 ∨ y % 120 = 49))
    (hz : 25 ≤ z ∧ (z = 25 ∨ z % 120 = 1 ∨ z % 120 = 49))
    (hw : 25 ≤ w ∧ (w = 25 ∨ w % 120 = 1 ∨ w % 120 = 49))
    (he : (x+y+z+w) % 240 = 220) :
    let W := fun t : ℕ => if t % 240 = 50 then (if t = 50 then 2 else 1) else 0
    W (x+y) + W (z+w) + (W (x+z) + W (y+w)) + (W (x+w) + W (y+z)) = 2 := by
  intro W
  have small (a : ℕ) (ha : 25 ≤ a ∧ (a=25 ∨ a%120=1 ∨ a%120=49)) :
      (a%120=25 ∨ a%120=1 ∨ a%120=49) ∧ a%120 ≤ 49 ∧ (a%120=25 ↔ a=25) := by omega
  obtain ⟨cx,bx,ex⟩ := small x hx
  obtain ⟨cy,by',ey⟩ := small y hy
  obtain ⟨cz,bz,ez⟩ := small z hz
  obtain ⟨cw,bw,ew⟩ := small w hw
  have sum : x%120 + y%120 + z%120 + w%120 = 100 := by omega
  have ne : ¬ (x%120=25 ∧ y%120=25 ∧ z%120=25 ∧ w%120=25) := by omega
  have modpair (a b : ℕ) (ha : a%120 ≤ 49) (hb : b%120 ≤ 49) :
      (a+b)%120 = a%120+b%120 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a%120+b%120 < 120)]
  have eqpair (a b : ℕ) (ha : 25 ≤ a) (hb : 25 ≤ b) : a+b=50 ↔ a=25 ∧ b=25 := by omega
  have hs := class_sum _ _ _ _ cx cy cz cw sum ne
  dsimp only at hs
  rw [lifts _ _ (show (x+y+(z+w))%240=220 by omega),
      lifts _ _ (show (x+z+(y+w))%240=220 by omega),
      lifts _ _ (show (x+w+(y+z))%240=220 by omega),
      modpair x y bx by', modpair x z bx bz, modpair x w bx bw]
  simp only [eqpair x y hx.1 hy.1, eqpair z w hz.1 hw.1, eqpair x z hx.1 hz.1,
      eqpair y w hy.1 hw.1, eqpair x w hx.1 hw.1, eqpair y z hy.1 hz.1]
  simpa only [ex,ey,ez,ew] using hs

/-- The six choices of a first pair have equal total weight over a
Cartesian fourth power, without any distinctness assumptions. -/
theorem symmetrize (P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) :
    let T := fun f : ℕ → ℕ → ℕ → ℕ → ℕ =>
      ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, f p q r s
    T (fun p q r s => F p q r s + F r s p q + (F p r q s + F q s p r) +
      (F p s q r + F q r p s)) = 6 * T F := by
  intro T
  have a (f : ℕ → ℕ → ℕ → ℕ → ℕ) : T (fun p q r s => f q p r s) = T f := by
    unfold T
    rw [sum_comm]
  have b (f : ℕ → ℕ → ℕ → ℕ → ℕ) : T (fun p q r s => f p r q s) = T f := by
    unfold T
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
  have c (f : ℕ → ℕ → ℕ → ℕ → ℕ) : T (fun p q r s => f p q s r) = T f := by
    unfold T
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  have h13 := b F
  have h14 := (c (fun p q r s => F p r q s)).trans h13
  have h23 := (a (fun p q r s => F p r q s)).trans h13
  have h24 := (a (fun p q r s => F p s q r)).trans h14
  have h34 := (b (fun p q r s => F q s p r)).trans h24
  simp only [T, sum_add_distrib] at h13 h14 h23 h24 h34 ⊢
  rw [h13,h14,h23,h24,h34]
  ring

/-- Identifying the unique convolution index of a pair of pair sums. -/
theorem pair_index (a b m : ℕ) :
    (if a+b = 240*m+220 then
       (if a%240 = 50 then (if a=50 then 2 else 1) else 0) else 0) =
    ∑ k ∈ range (m+1), (if k=0 then 2 else 1) *
      (if a=240*k+50 then 1 else 0) * (if b=240*(m-k)+170 then 1 else 0) := by
  by_cases h : a+b = 240*m+220 ∧ a%240 = 50
  · let k := a/240
    have hk : k ∈ range (m+1) := mem_range.mpr (by unfold k; omega)
    rw [if_pos h.1, if_pos h.2, sum_eq_single_of_mem k hk]
    · have ha : a = 240*k+50 := by unfold k; omega
      have hb : b = 240*(m-k)+170 := by omega
      rw [if_pos ha, if_pos hb, mul_one, mul_one]
      split_ifs <;> omega
    · intro j _ hj
      rw [if_neg (show a ≠ 240*j+50 by unfold k at hj; omega), mul_zero, zero_mul]
  rw [sum_eq_zero]
  · split_ifs <;> omega
  intro j hj
  rw [mem_range] at hj
  by_cases ha : a=240*j+50
  · rw [if_neg (show b ≠ 240*(m-j)+170 by omega), mul_zero]
  rw [if_neg ha, mul_zero, zero_mul]

theorem factor_pairs (P : Finset ℕ) (m : ℕ) :
    let B := fun t : ℕ => ∑ p ∈ P, ∑ q ∈ P, if p^2+q^2=t then 1 else 0
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, if p^2+q^2+(r^2+s^2) = 240*m+220 then
      (if (p^2+q^2)%240=50 then (if p^2+q^2=50 then 2 else 1) else 0) else 0) =
    ∑ k ∈ range (m+1), (if k=0 then 2 else 1) * B (240*k+50) * B (240*(m-k)+170) := by
  intro B
  simp_rw [pair_index]
  symm
  unfold B
  have expand (c : ℕ) (f g : ℕ → ℕ → ℕ) :
      c * (∑ p ∈ P, ∑ q ∈ P, f p q) * (∑ r ∈ P, ∑ s ∈ P, g r s) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, c * f p q * g r s := by
    rw [mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro q _
    simp only [mul_sum, mul_assoc]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]

/-- Exact support equivalence at each index. -/
theorem support (count : H1) (m : ℕ) :
    let P := (range (240*m+221)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
    let B := fun t : ℕ => ∑ p ∈ P, ∑ q ∈ P, if p^2 + q^2 = t then 1 else 0
    (0 < ∑ k ∈ range (m+1), B (240*k+50) * B (240*(m-k)+170)) ↔
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      240*m+220 = p^2 + q^2 + r^2 + s^2 := by
  intro P B
  have prime (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ 5 ≤ p := (mem_filter.mp hp).2
  have hcount := count P prime m
  have weight (k : ℕ) : 0 < (if k = 0 then 2 else 1 : ℕ) := by split <;> decide
  have pos := congrArg (fun a : ℕ => 0 < a) hcount
  dsimp only at pos
  have lift : 0 < ∑ k ∈ range (m+1), B (240*k+50) * B (240*(m-k)+170) ↔
      0 < 3 * ∑ k ∈ range (m+1), (if k = 0 then 2 else 1) *
        B (240*k+50) * B (240*(m-k)+170) := by
    have cancel (k t : ℕ) : 0 < (if k=0 then 2 else 1) * t ↔ 0 < t :=
      mul_pos_iff_of_pos_left (weight k)
    rw [mul_pos_iff_of_pos_left (by decide : 0 < (3:ℕ))]
    simp only [sum_pos_iff, mul_assoc, cancel]
  rw [lift, ← pos]
  have ind (x : ℕ) : 0 < (if x = 240*m+220 then 1 else 0 : ℕ) ↔ x = 240*m+220 := by
    split <;> omega
  simp only [sum_pos_iff, ind]
  constructor
  · rintro ⟨p,hp,q,hq,r,hr,s,hs,he⟩
    exact ⟨p,q,r,s,(prime _ hp).1,(prime _ hq).1,(prime _ hr).1,(prime _ hs).1,
      (prime _ hp).2,(prime _ hq).2,(prime _ hr).2,(prime _ hs).2,he.symm⟩
  · rintro ⟨p,q,r,s,hp,hq,hr,hs,h₁,h₂,h₃,h₄,he⟩
    have mem (a : ℕ) (ha : Nat.Prime a) (hb : 5 ≤ a) (hc : a^2 ≤ 240*m+220) : a ∈ P := by
      exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith),ha,hb⟩
    exact ⟨p,mem p hp h₁ (by omega),q,mem q hq h₂ (by omega),
      r,mem r hr h₃ (by omega),s,mem s hs h₄ (by omega),he.symm⟩

theorem criterion (count : H1) : OMA.R_wpc_four_prime_squares_R1_H2_R1.H1 ↔ H2 := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N, fun m hm => (support count m).mpr (h _ (by omega) (by omega))⟩
  · rintro ⟨M,h⟩
    refine ⟨240*M, ?_⟩
    intro n hn hc
    obtain ⟨p,q,r,s,hp,hq,hr,hs,h₁,h₂,h₃,h₄,he⟩ :=
      (support count (n/240)).mp (h _ (by omega))
    exact ⟨p,q,r,s,hp,hq,hr,hs,h₁,h₂,h₃,h₄,by omega⟩

theorem main : H1 → H2 → OMA.R_wpc_four_prime_squares_R1_H2_R1.H1 :=
  fun count => (criterion count).mpr

end OMA.R_wpc_four_prime_squares_R1_H2_R1_H1_R1
