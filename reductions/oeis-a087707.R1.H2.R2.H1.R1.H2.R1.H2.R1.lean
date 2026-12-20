import OMAReductions.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. The 32 classes and the weighted sum are from
@k-karthik-pai, reductions/oeis-a087707.R1.H2.R2.H1.R1.H2.R1.lean:67-91.
We use the sum update there in the opposite direction to recover the states.
The remaining estimate tests finite words modulo powers of five. Earlier
preimage restrictions on the ninth iterate are unnecessary for the implication.
-/

namespace OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-- For each C, at arbitrarily large lengths all high-complexity words with
an allowed six-digit prefix have a large least reverse residue. Only the first
3*L letters are tested. Block equality is taken up to swapping the two letters. -/
def H1 : Prop :=
  ∀ C K : ℕ, ∃ L : ℕ, K ≤ L ∧ 2 ≤ L ∧
    ∀ d : ℕ → ℕ,
      let S := fun t : ℕ => ∑ i ∈ Finset.range t, 5^(t-1-i)*3^i*d i
      (∀ i < 3*L, d i = 1 ∨ d i = 2) →
      (∃ a ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
        404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ),
        729 ∣ 5^6*a + S 6) →
      (∀ i j : ℕ, i < j → j ≤ 2*L →
        ¬ ((∀ r < L, d (i+r) = d (j+r)) ∨ (∀ r < L, d (i+r) + d (j+r) = 3))) →
      ∀ y < 5^(3*L), 3^(3*L)*y ≡ S (3*L) [MOD 5^(3*L)] →
        5^(3*L)*C < 3^(3*L)*(y+1)

/-- A collision of two blocks in a pair of finite state paths forces one
of two initial congruences. No global divisibility assumptions are needed. -/
def H2 : Prop :=
  ∀ (L : ℕ) (x y d e : ℕ → ℕ),
    (∀ r < L, 3*x (r+1) = 5*x r + d r) →
    (∀ r < L, 3*y (r+1) = 5*y r + e r) →
    ((∀ r < L, d r = e r) ∨ (∀ r < L, d r + e r = 3)) →
    x 0 ≡ y 0 [MOD 3^L] ∨ 3^L ∣ 2*(x 0+y 0)+3

lemma recover (a : ℕ) (d : ℕ → ℕ)
    (all : ∀ t : ℕ, 3 ^ t ∣ 5 ^ t * a +
      ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i) :
    ∃ x : ℕ → ℕ, x 0 = a ∧ ∀ i, 3*x (i+1) = 5*x i+d i := by
  choose x h using all
  refine ⟨x, ?_, ?_⟩
  · simpa using (h 0).symm
  intro t
  have update : (∑ i ∈ Finset.range t, 5^(t+1-1-i)*3^i*d i) =
      5 * ∑ i ∈ Finset.range t, 5^(t-1-i)*3^i*d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show t+1-1-i = t-1-i+1 by omega, pow_succ]
    ring
  have next := h (t+1)
  rw [Finset.sum_range_succ, update, show t+1-1-t = 0 by omega, pow_zero,
    pow_succ, pow_succ] at next
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^t)
  calc
    3^t*(3*x (t+1)) = 3^t*3*x (t+1) := by ring
    _ = 5*(5^t*a + ∑ i ∈ Finset.range t, 5^(t-1-i)*3^i*d i) + 3^t*d t := by
      rw [← next]
      ring
    _ = 3^t*(5*x t+d t) := by rw [h t]; ring

lemma growth (x d : ℕ → ℕ) (dig : ∀ i, d i = 1 ∨ d i = 2)
    (step : ∀ i, 3*x (i+1) = 5*x i+d i) (j : ℕ) :
    3^j*(x j+1) ≤ 5^j*(x 0+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have small : 3*(x (j+1)+1) ≤ 5*(x j+1) := by
      have := dig j
      have := step j
      omega
    calc
      3^(j+1)*(x (j+1)+1) = 3^j*(3*(x (j+1)+1)) := by ring
      _ ≤ 3^j*(5*(x j+1)) := Nat.mul_le_mul_left _ small
      _ = 5*(3^j*(x j+1)) := by ring
      _ ≤ 5*(5^j*(x 0+1)) := Nat.mul_le_mul_left _ ih
      _ = 5^(j+1)*(x 0+1) := by ring

lemma threshold (C L : ℕ) (h : 10*(Nat.log 2 C + 3) ≤ L) :
    4*(25^L*C) < 27^L := by
  let m := Nat.log 2 C + 3
  have lt : 4*C < 2^m := by
    have p := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
    unfold m
    rw [show Nat.log 2 C + 3 = (Nat.log 2 C).succ + 2 by omega, pow_add]
    omega
  have base : 25^10*2 ≤ 27^10 := by decide
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 10*m ≤ L from h)
  calc
    4*(25^L*C) = 25^L*(4*C) := by ring
    _ < 25^L*2^m := Nat.mul_lt_mul_of_pos_left lt (by positivity)
    _ = (25^10*2)^m*25^r := by rw [hr, pow_add, pow_mul, mul_pow]; ring
    _ ≤ (27^10)^m*27^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left base _) (Nat.pow_le_pow_left (by decide) _)
    _ = 27^L := by rw [hr, pow_add 27 (10*m) r, pow_mul 27 10 m]

lemma height (x d : ℕ → ℕ) (dig : ∀ i, d i = 1 ∨ d i = 2)
    (step : ∀ i, 3*x (i+1) = 5*x i+d i) (L : ℕ)
    (big : 10*(Nat.log 2 (x 0+1) + 3) ≤ L) : 4*(x (2*L)+1) < 3^L := by
  apply Nat.lt_of_mul_lt_mul_left
  calc
    3^(2*L)*(4*(x (2*L)+1)) = 4*(3^(2*L)*(x (2*L)+1)) := by ring
    _ ≤ 4*(5^(2*L)*(x 0+1)) := Nat.mul_le_mul_left _ (growth x d dig step _)
    _ < 3^(2*L)*3^L := by
      rw [← pow_add, show 2*L+L = 3*L by omega, pow_mul, pow_mul]
      exact threshold _ _ big

lemma separated (collision : H2) (x d : ℕ → ℕ) (dig : ∀ i, d i = 1 ∨ d i = 2)
    (step : ∀ i, 3*x (i+1) = 5*x i+d i) (L : ℕ)
    (big : 10*(Nat.log 2 (x 0+1) + 3) ≤ L) (i j : ℕ) (ij : i < j) (bound : j ≤ 2*L) :
    ¬ ((∀ r < L, d (i+r) = d (j+r)) ∨ (∀ r < L, d (i+r)+d (j+r) = 3)) := by
  intro bad
  have inc : StrictMono x := strictMono_nat_of_lt_succ (fun k => by
    have := dig k
    have := step k
    omega)
  have hi := inc ij
  have hj := inc.monotone bound
  have top := height x d dig step L big
  rcases collision L (fun r => x (i+r)) (fun r => x (j+r))
    (fun r => d (i+r)) (fun r => d (j+r)) (fun r _ => step (i+r))
    (fun r _ => step (j+r)) bad with eq | comp
  · change x i ≡ x j [MOD 3^L] at eq
    have := eq.add_le_of_lt hi
    omega
  · change 3^L ∣ 2*(x i+x j)+3 at comp
    have := Nat.le_of_dvd (by omega : 0 < 2*(x i+x j)+3) comp
    omega


/-- In particular, even an eventually complementary shift is impossible. -/
lemma no_shift (collision : H2) (x d : ℕ → ℕ) (dig : ∀ i, d i = 1 ∨ d i = 2)
    (step : ∀ i, 3*x (i+1) = 5*x i+d i) (N p : ℕ) (hp : 0 < p) :
    ¬ ((∀ i ≥ N, d i = d (i+p)) ∨ (∀ i ≥ N, d i+d (i+p) = 3)) := by
  intro shift
  let L := 10*(Nat.log 2 (x 0+1) + 3) + N + p
  apply separated collision x d dig step L (by unfold L; omega) N (N+p)
    (by omega) (by unfold L; omega)
  rcases shift with h|h
  · left
    intro r _
    rw [show N+p+r = N+r+p by omega]
    exact h _ (by omega)
  · right
    intro r _
    rw [show N+p+r = N+r+p by omega]
    exact h _ (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro reverseBound collision n _ _ _ a cls d dig
  by_contra! all
  obtain ⟨x, _, step⟩ := recover a d all
  obtain ⟨L, big, _, rev⟩ :=
    reverseBound (x 0+1) (10*(Nat.log 2 (x 0+1) + 3))
  let S := fun t : ℕ => ∑ i ∈ Finset.range t, 5^(t-1-i)*3^i*d i
  have six : 729 ∣ 5^6*(a%729)+S 6 :=
    ((((Nat.mod_modEq a 729).mul_left (5^6)).add_right (S 6)).dvd_iff
      (dvd_refl _)).mpr (all 6)
  let t := 3*L
  have exp : 5^t*x 0 + S t = 3^t*x t :=
    OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1.expansion x d step t
  have bound : 3^t*(x t%5^t) ≡ S t [MOD 5^t] := by
    apply ((Nat.mod_modEq (x t) (5^t)).mul_left (3^t)).trans
    rw [← exp]
    exact Nat.ModEq.modulus_mul_add
  have low := rev d (fun i _ => dig i) ⟨a%729, cls, six⟩
    (separated collision x d dig step L big) (x t%5^t) (Nat.mod_lt _ (by positivity)) bound
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (3^t)
    (Nat.add_le_add_right (Nat.mod_le (x t) (5^t)) 1)).trans (growth x d dig step t))) low

end OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1_H2_R1
