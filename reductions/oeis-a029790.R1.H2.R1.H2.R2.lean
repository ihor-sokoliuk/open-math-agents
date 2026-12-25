import OMAReductions.R_oeis_a029790_R1_H2_R1
import Mathlib

/-!
# Carries for the surviving decimal alphabets of A029790

Read the input from low to high. A state stores the input prefix u
and the two remaining carries C and D. The transition totals X and Y
yield one digit each and the new carries. The terminal test uses the
ordinary unpadded digits of the final carries.

The masks are the exact residual list of the parent. The earlier
team observation by @MBimrose explains why a units-only test fails.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a029790_R1_H2_R1_H2_R2

open OMA.S_oeis_a029790

/-- A surviving full-support input must share a digit with a terminal carry. -/
def H1 : Prop := ∀ (n r : ℕ) (u a C D X Y : ℕ → ℕ),
    0 < n → r = (Nat.digits 10 n).length → u r = n →
    (((List.range 10).filter fun d => (Nat.digits 10 n).contains d).map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ) →
    u 0 = 0 → C 0 = 0 → D 0 = 0 →
    (∀ i < r, u (i+1) = u i + 10^i * a i ∧
      X i = C i + 2*u i*a i + a i^2*10^i ∧
      Y i = D i + 3*u i^2*a i + 3*u i*a i^2*10^i + a i^3*(10^i)^2 ∧
      C (i+1) = X i / 10 ∧ D (i+1) = Y i / 10) →
    (∀ i < r, a i ∈ Nat.digits 10 n ∧
      X i % 10 ∉ Nat.digits 10 n ∧ Y i % 10 ∉ Nat.digits 10 n) →
    ∃ d ∈ Nat.digits 10 n, d ∈ Nat.digits 10 (C r) ∨ d ∈ Nat.digits 10 (D r)

/-- The carry calculation is exact even when some intermediate
input states have fewer than i significant digits. -/
def H2 : Prop := ∀ (r : ℕ) (u a C D X Y : ℕ → ℕ),
    u 0 = 0 → C 0 = 0 → D 0 = 0 →
    (∀ i < r, u (i+1) = u i + 10^i * a i ∧
      X i = C i + 2*u i*a i + a i^2*10^i ∧
      Y i = D i + 3*u i^2*a i + 3*u i*a i^2*10^i + a i^3*(10^i)^2 ∧
      C (i+1) = X i / 10 ∧ D (i+1) = Y i / 10) →
    C r = (u r)^2 / 10^r ∧ D r = (u r)^3 / 10^r ∧
    ∀ i < r, X i % 10 = (u r)^2 / 10^i % 10 ∧ Y i % 10 = (u r)^3 / 10^i % 10

/-- A genuine output digit occurs either in a tested place or in the
ordinary unpadded list of the high quotient. -/
theorem low_or_high {m d : ℕ} (r : ℕ) (h : d ∈ Nat.digits 10 m) :
    (∃ i < r, d = m / 10^i % 10) ∨ d ∈ Nat.digits 10 (m / 10^r) := by
  induction r generalizing m with
  | zero => right; simpa using h
  | succ r ih =>
    have hm : m ≠ 0 := by
      intro eq
      subst m
      simp at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)] at h
    rcases List.mem_cons.mp h with head | rest
    · exact Or.inl ⟨0,by omega,by simpa using head⟩
    rcases ih rest with ⟨i,hi,hit⟩ | last
    · exact Or.inl ⟨i+1,by omega,by simpa only [Nat.div_div_eq_div_mul,pow_succ'] using hit⟩
    · right
      simpa only [Nat.div_div_eq_div_mul,pow_succ'] using last

theorem append_digit (n i : ℕ) :
    n % 10^(i+1) = n % 10^i + 10^i * (n / 10^i % 10) := by
  have h := Nat.mod_add_div (n % (10^i * 10)) (10^i)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
  rw [pow_succ]
  exact h.symm

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1_H2_R1.H2 := by
  intro hit exactness n mask good
  obtain ⟨hn,safe⟩ := good
  let r := (Nat.digits 10 n).length
  let u (i : ℕ) := n % 10^i
  let a (i : ℕ) := n / 10^i % 10
  let C : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun i c => (c + 2*u i*a i + a i^2*10^i) / 10)
  let D : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun i c => (c + 3*u i^2*a i + 3*u i*a i^2*10^i + a i^3*(10^i)^2) / 10)
  let X := fun i => C i + 2*u i*a i + a i^2*10^i
  let Y := fun i => D i + 3*u i^2*a i + 3*u i*a i^2*10^i + a i^3*(10^i)^2
  have last : u r = n := Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide))
  have zero : u 0 = 0 := by simp [u,Nat.mod_one]
  have step :
    (∀ i < r, u (i+1) = u i + 10^i * a i ∧
      X i = C i + 2*u i*a i + a i^2*10^i ∧
      Y i = D i + 3*u i^2*a i + 3*u i*a i^2*10^i + a i^3*(10^i)^2 ∧
      C (i+1) = X i / 10 ∧ D (i+1) = Y i / 10) :=
    fun i _ => ⟨append_digit n i,rfl,rfl,rfl,rfl⟩
  obtain ⟨cs,ds,digits⟩ := exactness r u a C D X Y zero rfl rfl step
  rw [last] at cs ds digits
  have survives (i : ℕ) (hi : i < r) :
      a i ∈ Nat.digits 10 n ∧ X i % 10 ∉ Nat.digits 10 n ∧ Y i % 10 ∉ Nat.digits 10 n := by
    have le : 10^i ≤ n := (Nat.lt_digits_length_iff (by decide) n).mp hi
    have sq : n ≤ n^2 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 2 by decide)
    have cu : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 3 by decide)
    rw [(digits i hi).1, (digits i hi).2]
    exact ⟨OMA.R_oeis_a029790_R1.digit_at_mem i n le,
      fun h => (safe _ h).1 (OMA.R_oeis_a029790_R1.digit_at_mem i _ (le.trans sq)),
      fun h => (safe _ h).2 (OMA.R_oeis_a029790_R1.digit_at_mem i _ (le.trans cu))⟩
  obtain ⟨d,hd,bad⟩ := hit n r u a C D X Y hn rfl last mask zero rfl rfl step survives
  rw [cs, ds] at bad
  rcases bad with h | h
  · exact (safe d hd).1 ((OMA.R_oeis_a029790_R1.digits_after _ _).subset h)
  · exact (safe d hd).2 ((OMA.R_oeis_a029790_R1.digits_after _ _).subset h)

theorem necessary (parent : OMA.R_oeis_a029790_R1_H2_R1.H2) (exactness : H2) : H1 := by
  intro n r u a C D X Y hn _ last mask hu hc hd step survives
  obtain ⟨cs,ds,digits⟩ := exactness r u a C D X Y hu hc hd step
  rw [last] at cs ds digits
  by_contra no
  apply parent n mask
  refine ⟨hn,?_⟩
  intro d h
  constructor
  · intro e
    rcases low_or_high r e with ⟨i,hi,eq⟩ | tail
    · exact (survives i hi).2.1 (by rw [(digits i hi).1, ← eq]; exact h)
    · exact no ⟨d,h,Or.inl (by rw [cs]; exact tail)⟩
  · intro e
    rcases low_or_high r e with ⟨i,hi,eq⟩ | tail
    · exact (survives i hi).2.2 (by rw [(digits i hi).2, ← eq]; exact h)
    · exact no ⟨d,h,Or.inr (by rw [ds]; exact tail)⟩

end OMA.R_oeis_a029790_R1_H2_R1_H2_R2

