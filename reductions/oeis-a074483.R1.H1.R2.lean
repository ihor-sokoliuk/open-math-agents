import OMAReductions.R_oeis_a074483_R1

/-!
# A finite repetition test for A074483

Based on the team desk note on the lag-p error and periodic quotient
increments at oeis-a074483.R1.H1, and the parent row_step and fixed_ray
of @diptobiswas. A logarithmic buffer replaces the infinite periodic tail.
A repeated block may have any period, including a constant pattern.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a074483_R1_H1_R2

open OMA.S_oeis_a074483

/-- Seek one block of period p and length at least 3p + L on the monotone tail.
The choice of length is logarithmic in the terminal index beyond the three copies. -/
def H1 : Prop := ∀ n : ℕ, ¬ (∃ j : ℕ, 3 ≤ j ∧ n+j+2 = 2^j) →
    ∀ K : ℕ, (∀ k ≥ K, b n k / (k+n) ≤ b n (k+1) / (k+1+n)) →
    ∃ k N p L : ℕ, 0 < k ∧ K ≤ k ∧ 0 < p ∧ 3*p+L ≤ N ∧ k+n+N ≤ 2^L ∧
      let q := fun i : ℕ => (↑(b n (k+i) / (k+i+n)) : ℤ)
      let c := fun i => q (i+1) - q i
      ∀ i : ℕ, i+p < N → c (i+p) = c i

/-- A finite lag recurrence with a terminal bound forces two matching
length-p windows at distance strictly smaller than p. -/
def H2 : Prop := ∀ (p L : ℕ) (c h : ℕ → ℤ), 1 < p →
    (∀ i, i < 2*p+L → c i = 0 ∨ c i = 1) →
    (∀ i, i < 2*p+L → h (i+1) = 2*h i - p*c i) →
    -(2:ℤ)^L < h (2*p+L) → h (2*p+L) < p + (2:ℤ)^L →
    ∃ a d : ℕ, a < p ∧ 0 < d ∧ d < p ∧ ∀ s < p, c (a+s) = c (a+d+s)


theorem shorten {c : ℕ → ℤ} {N p a d : ℕ}
    (many : 3*p ≤ N) (per : ∀ i, i+p < N → c (i+p) = c i)
    (ha : a < p) (hd : d < p) (eq : ∀ s < p, c (a+s) = c (a+d+s)) :
    ∀ i, i+d < N → c (i+d) = c i := by
  have window (i : ℕ) (lo : a ≤ i) (hi : i < a+p) : c (i+d) = c i := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_right_comm, eq s (by omega)]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases low : i < a
    · rw [← per (i+d) (by omega), ← per i (by omega), Nat.add_right_comm]
      exact window _ (by omega) (by omega)
    by_cases mid : i < a+p
    · exact window i (by omega) mid
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
    rw [add_comm p j, Nat.add_right_comm, per (j+d) (by omega), per j (by omega)]
    exact ih j (by omega) (by omega)

/-- Division by the growing modulus permits an increase by at most one. -/
theorem increment (n k : ℕ) (hk : 0 < k) :
    b n (k+1) / (k+1+n) ≤ b n k / (k+n) + 1 := by
  have h := Nat.mod_add_div (b n k) (k+n)
  have r := Nat.mod_lt (b n k) (show 0 < k+n by omega)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k+1+n),
      OMA.R_oeis_a074483_R1.row_step n k hk]
  rw [Nat.add_right_comm k 1 n]
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [Nat.mul_comm (k+n), Nat.mul_add] at h
  generalize b n k / (k+n) = q at h ⊢
  omega

theorem size (n k : ℕ) (hk : 0 < k) : b n k / (k+n) ≤ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      exact Nat.div_le_self 1 _
    have := increment n k (by omega)
    have := ih (by omega)
    omega

/-- The signed remainder minus the quotient has a particularly simple recurrence. -/
theorem error_step (n k : ℕ) (hk : 0 < k) :
    let q := fun i : ℕ => (↑(b n i / (i+n)) : ℤ)
    let e := fun i : ℕ => (↑(b n i % (i+n)) : ℤ) - q i
    e (k+1) = 2 * e k - (k + (n:ℤ) + 2) * (q (k+1) - q k) := by
  dsimp only
  have r := OMA.R_oeis_a074483_R1.row_step n k hk
  have h := Nat.mod_add_div (b n k) (k+n)
  have h' := Nat.mod_add_div (b n (k+1)) (k+1+n)
  zify at r h h'
  push_cast at r h h' ⊢
  linear_combination h' + r - h

theorem period_one (collide : H2) {t N L : ℕ} {c e : ℕ → ℤ}
    (bit : ∀ i < N, c i = 0 ∨ c i = 1)
    (recE : ∀ i, e (i+1) = 2*e i - ((t:ℤ)+i+2)*c i)
    (lag : ∀ i p : ℕ, i+p ≤ N → -(t:ℤ)-i-p < e (i+p) - e i ∧ e (i+p) - e i < t+(i:ℤ)+p)
    (buf : t + N ≤ 2^L)
    (rep : ∃ p : ℕ, 0 < p ∧ 3*p+L ≤ N ∧ ∀ i, i+p < N → c (i+p) = c i) :
    ∀ i < N, c i = c 0 := by
  classical
  let p := Nat.find rep
  obtain ⟨hp,room,per⟩ := Nat.find_spec rep
  change 0 < p at hp
  change 3*p+L ≤ N at room
  change ∀ i, i+p < N → c (i+p) = c i at per
  have one : p = 1 := by
    by_contra np
    let h := fun i => e (i+p) - e i
    have step (i : ℕ) (hi : i < 2*p+L) : h (i+1) = 2*h i - p*c i := by
      dsimp only [h]
      rw [Nat.add_right_comm, recE (i+p), recE i, per i (by omega)]
      push_cast
      ring
    have edge := lag (2*p+L) p (by omega)
    have large : (t:ℤ)+N ≤ 2^L := by exact_mod_cast buf
    obtain ⟨a,d,ha,hd,hd',eq⟩ := collide p L c h (by omega)
      (fun i hi => bit i (by omega)) step (by dsimp only [h]; omega) (by dsimp only [h]; omega)
    have le : p ≤ d := Nat.find_min' rep
      ⟨hd, by omega, shorten (by omega) per ha hd' eq⟩
    omega
  rw [one] at per
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (per i hi).trans (ih (by omega))

theorem zero_error {t N L : ℕ} {c e : ℕ → ℤ}
    (bit : c 0 = 0 ∨ c 0 = 1)
    (recE : ∀ i, e (i+1) = 2*e i - ((t:ℤ)+i+2)*c i)
    (bound : ∀ i : ℕ, -(t:ℤ)-i ≤ e i ∧ e i < (t:ℤ)+i)
    (buf : t + N ≤ 2^L) (room : 3 + L ≤ N)
    (flat : ∀ i < N, c i = c 0) : e 0 = 0 := by
  have stretch (i : ℕ) (hi : i ≤ L) :
      e i - ((t:ℤ)+i+3)*c 0 = 2^i * (e 0 - ((t:ℤ)+3)*c 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [recE, flat i (by omega), pow_succ]
      push_cast
      linear_combination 2 * ih (by omega)
  have big : (t:ℤ)+N ≤ 2^L := by exact_mod_cast buf
  have v := stretch L le_rfl
  have u := bound L
  have w := bound 0
  have neg (z : ℤ) (hz : z ≤ -1) : 2^L * z ≤ -(2:ℤ)^L := by
    simpa using mul_le_mul_of_nonneg_left hz (show (0:ℤ) ≤ 2^L by positivity)
  rcases bit with hb | hb
  · simp only [hb,mul_zero,sub_zero] at v
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl | hg
    · have := neg (e 0) (by omega)
      omega
    · have hn := neg (-e 0) (by omega)
      rw [mul_neg] at hn
      omega
  · simp only [hb,mul_one] at v
    have hn := mul_le_mul_of_nonneg_left
      (show e 0 - ((t:ℤ)+3) ≤ -3 by omega) (show (0:ℤ) ≤ 2^L by positivity)
    rw [mul_neg] at hn
    omega

/-- A long enough periodic run forces an exact ray already at its first
index. The quotient need only be nondecreasing on the finite block. -/
theorem periodic_block (collide : H2) {n k N p L : ℕ} (hk : 0 < k)
    (m : ∀ i < N, b n (k+i) / (k+i+n) ≤ b n (k+i+1) / (k+i+1+n))
    (hp : 0 < p) (room : 3*p+L ≤ N) (buf : k+n+N ≤ 2^L)
    (per : let q := fun i : ℕ => (↑(b n (k+i) / (k+i+n)) : ℤ)
           let c := fun i => q (i+1) - q i
           ∀ i : ℕ, i+p < N → c (i+p) = c i) :
    b n k % (k+n) = b n k / (k+n) := by
  let q := fun i : ℕ => (↑(b n (k+i) / (k+i+n)) : ℤ)
  let r := fun i : ℕ => (↑(b n (k+i) % (k+i+n)) : ℤ)
  let c := fun i => q (i+1) - q i
  let e := fun i => r i - q i
  change ∀ i : ℕ, i+p < N → c (i+p) = c i at per
  have bit (i : ℕ) (hiN : i < N) : c i = 0 ∨ c i = 1 := by
    have lo := m i hiN
    have hi := increment n (k+i) (by omega)
    dsimp only [c, q]
    rw [← Nat.add_assoc k i 1]
    omega
  have recE (i : ℕ) : e (i+1) = 2*e i - (↑(k+n) + (i:ℤ)+2)*c i := by
    dsimp only [e,r,c,q]
    rw [← Nat.add_assoc k i 1]
    simpa only [Nat.cast_add, add_right_comm (k:ℤ) (n:ℤ) (i:ℤ)]
      using error_step n (k+i) (by omega)
  have rem (i : ℕ) : 0 ≤ r i ∧ r i < (k:ℤ)+n+i := by
    have := Nat.mod_lt (b n (k+i)) (show 0 < k+i+n by omega)
    dsimp only [r]
    omega
  have bound (i : ℕ) : -(↑(k+n):ℤ)-i ≤ e i ∧ e i < (↑(k+n):ℤ)+i := by
    have := rem i
    have sizeBound := size n (k+i) (by omega)
    dsimp only [e,q]
    generalize b n (k+i) / (k+i+n) = m' at sizeBound ⊢
    omega
  have lag (i d : ℕ) (hN : i+d ≤ N) :
      -(↑(k+n):ℤ)-i-d < e (i+d) - e i ∧ e (i+d) - e i < (↑(k+n):ℤ)+i+d := by
    have diff : 0 ≤ q (i+d) - q i ∧ q (i+d) - q i ≤ d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have prev := ih (by omega)
        have j := bit (i+d) (by omega)
        dsimp only [c] at j
        rw [← Nat.add_assoc]
        omega
    have u := rem i
    have v := rem (i+d)
    dsimp only [e]
    omega
  have flat := period_one collide bit recE lag buf ⟨p,hp,room,per⟩
  have zero := zero_error (bit 0 (by omega)) recE bound buf (by omega) flat
  dsimp only [e,r,q,Nat.add_zero] at zero
  omega

theorem main : H1 → H2 → OMA.R_oeis_a074483_R1.H1 := by
  intro pattern collide n nspecial mono
  obtain ⟨K,m⟩ := mono
  obtain ⟨k,N,p,L,hk,hK,hp,room,buf,per⟩ := pattern n nspecial K m
  have eq := periodic_block (n:=n) (p:=p) collide hk
    (fun i _ => m (k+i) (by omega)) hp room buf per
  let Q := b n k / (k+n)
  have small := Nat.mod_lt (b n k) (show 0 < k+n by omega)
  rw [eq] at small
  have ray : b n k = Q*(k+n+1) := by
    have decomp := Nat.mod_add_div (b n k) (k+n)
    rw [eq, Nat.mul_comm (k+n)] at decomp
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact decomp.symm
  refine ⟨Q,k,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [OMA.R_oeis_a074483_R1.fixed_ray hk small ray i]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k+i+n), Nat.succ_mul, Nat.mul_add Q _ 1,
    Nat.mul_one]
  omega

end OMA.R_oeis_a074483_R1_H1_R2

