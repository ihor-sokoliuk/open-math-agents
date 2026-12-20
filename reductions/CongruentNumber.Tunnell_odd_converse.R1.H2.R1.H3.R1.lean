import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1

/-! Signed binary theta sums and a complementary-divisor test for the odd converse. -/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H3_R1

open Finset

/-- Binary norm representation formula in the two possible odd residue
classes. The character sum counts each representation up to overall sign. -/
def H1 : Prop :=
  ∀ m : ℕ, (m % 8 = 1 ∨ m % 8 = 3) →
    let I := Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m : ℤ)
    (((I ×ˢ I).filter fun p => (m : ℤ) = 2 * p.1^2 + p.2^2).card : ℤ) =
      2 * ∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1

/-- A test involving only positive indices and divisor sums. In the
3 mod 8 class include the unsigned mod-8 sieve and discard prime n.
The requested three squares are an arithmetic progression up to scale. -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
    let D : ℕ → ℤ := fun m =>
      ∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1
    let Z := (Icc 1 (Nat.sqrt n)).filter fun z => 8*z^2 < n
    (n % 8 = 3 → ¬ n.Prime ∧
      (8 : ℤ) ∣ D n + 2 * ∑ z ∈ Z, ((n-8*z^2).divisors.card : ℤ)) →
    D n + 2 * (∑ z ∈ Z, (if z % 2 = 0 then (1 : ℤ) else -1) * D (n-8*z^2)) = 0 →
    ∃ a b c r : ℕ, 0 < r ∧ a^2 + n*r^2 = b^2 ∧ b^2 + n*r^2 = c^2

/-- Pairing complementary divisors of a number congruent to 3 modulo 8. -/
def H3 : Prop :=
  ∀ m : ℕ, m % 8 = 3 →
    (2 : ℤ) ∣ (m.divisors.card : ℤ) ∧
    (4 : ℤ) ∣ (∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1)
      - (m.divisors.card : ℤ)

theorem in_box {x : ℤ} {n : ℕ} (h : x^2 ≤ n) :
    x ∈ Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ) := by
  have hs : x.natAbs^2 ≤ n := by
    have h' : (x.natAbs : ℤ)^2 ≤ (n : ℤ) := by simpa using h
    exact_mod_cast h'
  have hx := Nat.le_sqrt'.mpr hs
  rw [mem_Icc]
  omega

theorem even_change (n : ℕ) :
    let I := Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    ((I ×ˢ I ×ˢ I).filter (fun p => (n : ℤ) = 2*p.1^2 + p.2.1^2 + 32*p.2.2^2)).card =
    ((I ×ˢ I ×ˢ I).filter (fun p =>
      (n : ℤ) = 2*p.1^2 + p.2.1^2 + 8*p.2.2^2 ∧ p.2.2 % 2 = 0)).card := by
  intro I
  refine card_bij' (fun p _ => (p.1, p.2.1, 2*p.2.2))
    (fun p _ => (p.1, p.2.1, p.2.2/2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    simp only [mem_filter, mem_product] at *
    obtain ⟨⟨hx, hy, hz⟩, he⟩ := h
    exact ⟨⟨hx, hy, in_box (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])⟩,
      by nlinarith, by omega⟩
  · rintro ⟨x,y,z⟩ h
    simp only [mem_filter, mem_product] at *
    obtain ⟨⟨hx, hy, hz⟩, he, hp⟩ := h
    have he' : (n : ℤ) = 2*x^2 + y^2 + 32*(z/2)^2 := by
      rw [show 32*(z/2)^2 = 8*z^2 by
        calc
          _ = 8 * (2*(z/2))^2 := by ring
          _ = _ := by rw [show 2*(z/2)=z by omega]]
      exact he
    exact ⟨⟨hx, hy, in_box (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z/2)])⟩, he'⟩
  · rintro ⟨x,y,z⟩ _
    simp
  · rintro ⟨x,y,z⟩ h
    simp only [mem_filter, Prod.mk.injEq, true_and] at *
    omega

theorem fold_signs (f : ℤ → ℤ) (h : ∀ z, f (-z) = f z) (M : ℕ) :
    ∑ z ∈ Icc (-(M : ℤ)) (M : ℤ), f z = f 0 + 2 * ∑ z ∈ Icc 1 M, f z := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hi : Icc (-((M+1 : ℕ) : ℤ)) ((M+1 : ℕ) : ℤ) =
        insert (-((M+1 : ℕ) : ℤ)) (insert ((M+1 : ℕ) : ℤ) (Icc (-(M : ℤ)) (M : ℤ))) := by
      ext z
      simp only [mem_Icc, mem_insert]
      omega
    have hj : Icc 1 (M+1) = insert (M+1) (Icc 1 M) := by
      ext z
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, hj, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), sum_insert (by simp), ih, h]
    ring

theorem slices (n : ℕ) (I : Finset ℤ) (r : ℤ) :
    (((I ×ˢ I ×ˢ I).filter fun p =>
      (n : ℤ) = 2*p.1^2 + p.2.1^2 + 8*p.2.2^2 ∧ p.2.2 % 2 = r).card : ℤ) =
    ∑ z ∈ I, if z % 2 = r then
      (((I ×ˢ I).filter fun p => (n : ℤ) = 2*p.1^2 + p.2^2 + 8*z^2).card : ℤ)
      else 0 := by
  rw [← sum_boole]
  let f : ℤ × ℤ × ℤ → ℤ := fun p =>
    if (n : ℤ) = 2*p.2.1^2 + p.2.2^2 + 8*p.1^2 ∧ p.1 % 2 = r then 1 else 0
  trans ∑ p ∈ I ×ˢ I ×ˢ I, f p
  · refine sum_bij' (fun p _ => (p.2.2, p.1, p.2.1)) (fun p _ => (p.2.1, p.2.2, p.1))
      ?_ ?_ ?_ ?_ ?_
    all_goals rintro ⟨x,y,z⟩ h; simp only [mem_product] at * <;> tauto
  · rw [sum_product]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z % 2 = r
    · rw [if_pos h, ← sum_boole]
      simp [f, h]
    · simp [f, h]

theorem binary_slice (h : H1) {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 3)
    (z : ℕ) (hz : 8*z^2 < n) :
    let I := Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    let m := n - 8*z^2
    (((I ×ˢ I).filter fun p =>
      (n : ℤ) = 2*p.1^2 + p.2^2 + 8*(z:ℤ)^2).card : ℤ) =
    2 * ∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1 := by
  intro I m
  have hmn : m ≤ n := Nat.sub_le _ _
  have he : (m : ℤ) = (n : ℤ) - 8*(z:ℤ)^2 := by
    dsimp [m]
    rw [Nat.cast_sub hz.le]
    norm_num
  have hm : m % 8 = 1 ∨ m % 8 = 3 := by dsimp [m]; omega
  let J := Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m : ℤ)
  have hs : J ⊆ I := by
    have hsqrt := Nat.sqrt_le_sqrt hmn
    intro x hx
    simp only [J, I, mem_Icc] at *
    omega
  have hc : ((I ×ˢ I).filter fun p =>
      (n : ℤ) = 2*p.1^2 + p.2^2 + 8*(z:ℤ)^2) =
      ((J ×ˢ J).filter fun p => (m : ℤ) = 2*p.1^2 + p.2^2) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨_, hx⟩
      have hf : (m : ℤ) = 2*x^2 + y^2 := by linarith
      exact ⟨⟨in_box (by nlinarith [sq_nonneg x, sq_nonneg y]),
        in_box (by nlinarith [sq_nonneg x, sq_nonneg y])⟩, hf⟩
    · rintro ⟨⟨hx,hy⟩,hf⟩
      exact ⟨⟨hs hx,hs hy⟩, by linarith⟩
  rw [hc]
  exact h m hm

theorem theta_zero (h : H1) {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 3) :
    let I := Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    let D : ℕ → ℤ := fun m =>
      ∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1
    let Z := (Icc 1 (Nat.sqrt n)).filter fun z => 8*z^2 < n
    ((I ×ˢ I ×ˢ I).filter (fun p => (n : ℤ) = 2*p.1^2 + p.2.1^2 + 32*p.2.2^2)).card =
    ((I ×ˢ I ×ˢ I).filter (fun p =>
      (n : ℤ) = 2*p.1^2 + p.2.1^2 + 8*p.2.2^2 ∧ p.2.2 % 2 = 1)).card →
    D n + 2 * (∑ z ∈ Z, (if z % 2 = 0 then (1 : ℤ) else -1) * D (n-8*z^2)) = 0 := by
  intro I D Z hc
  let f : ℤ → ℤ := fun z => (if z % 2 = 0 then 1 else -1) *
    (((I ×ˢ I).filter fun p => (n : ℤ) = 2*p.1^2 + p.2^2 + 8*z^2).card : ℤ)
  have hsum : ∑ z ∈ I, f z = 0 := by
    have he := congrArg (fun t : ℕ => (t : ℤ)) ((even_change n).symm.trans hc)
    rw [slices, slices, ← sub_eq_zero, ← sum_sub_distrib] at he
    refine Eq.trans (sum_congr rfl fun z _ => ?_) he
    dsimp [f, I]
    by_cases hz : z % 2 = 0
    · simp [hz]
    · simp [show z % 2 = 1 by omega]
  have hsym (z : ℤ) : f (-z) = f z := by
    dsimp [f]
    simp only [neg_sq, show (-z) % 2 = z % 2 by omega]
  have hz : f 0 = 2 * D n := by
    have he := binary_slice h hn 0 (by simp; omega)
    simpa [f, I, D] using he
  have hs : (∑ z ∈ Icc 1 (Nat.sqrt n), f z) =
      2 * ∑ z ∈ Z, (if z % 2 = 0 then (1 : ℤ) else -1) * D (n-8*z^2) := by
    dsimp [Z]
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hs : 8*z^2 < n
    · rw [if_pos hs]
      have hcast : ((z : ℤ) % 2 = 0) ↔ z % 2 = 0 := by omega
      dsimp [f]
      rw [if_congr hcast rfl rfl, binary_slice h hn z hs]
      dsimp [D]
      ring
    · have hgt : (n : ℤ) < 8*(z:ℤ)^2 := by exact_mod_cast (show n < 8*z^2 by omega)
      have he : ((I ×ˢ I).filter fun p => (n : ℤ) = 2*p.1^2 + p.2^2 + 8*(z:ℤ)^2) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p _
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      dsimp [f]
      rw [if_neg hs, he]
      simp
  rw [fold_signs f hsym, hz, hs] at hsum
  linarith

theorem unsigned_test (h : H3) {n : ℕ} (hn : n % 8 = 3) :
    let D : ℕ → ℤ := fun m =>
      ∑ d ∈ m.divisors, if d % 8 = 1 ∨ d % 8 = 3 then (1 : ℤ) else -1
    let Z := (Icc 1 (Nat.sqrt n)).filter fun z => 8*z^2 < n
    D n + 2 * (∑ z ∈ Z, (if z % 2 = 0 then (1 : ℤ) else -1) * D (n-8*z^2)) = 0 →
    ¬ n.Prime ∧ (8 : ℤ) ∣ D n + 2 * ∑ z ∈ Z, ((n-8*z^2).divisors.card : ℤ) := by
  intro D Z he
  let f : ℕ → ℤ := fun z => (if z % 2 = 0 then 1 else -1) * D (n-8*z^2)
  let g : ℕ → ℤ := fun z => ((n-8*z^2).divisors.card : ℤ)
  have hs (z : ℕ) (hz : z ∈ Z) :
      (2 : ℤ) ∣ g z ∧ (4 : ℤ) ∣ D (n-8*z^2) - g z := by
    have := (mem_filter.mp hz).2
    exact h _ (by omega)
  have h2 : (2 : ℤ) ∣ ∑ z ∈ Z, g z := dvd_sum fun z hz => (hs z hz).1
  have h4 : (4 : ℤ) ∣ (∑ z ∈ Z, f z) - ∑ z ∈ Z, g z := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro z hz
    obtain ⟨h₁,h₂⟩ := hs z hz
    dsimp [f]
    split <;> simp only [one_mul, neg_mul] <;> omega
  change D n + 2 * (∑ z ∈ Z, f z) = 0 at he
  have h8 : (8 : ℤ) ∣ D n + 2 * ∑ z ∈ Z, g z := by omega
  refine ⟨fun hp => ?_, h8⟩
  have hu : D n = 2 := by
    dsimp [D]
    rw [hp.divisors, sum_insert (by simp [Ne.symm hp.ne_one]), sum_singleton]
    norm_num [hn]
  omega

theorem congruent_of_progression {a b c r n : ℕ}
    (hr : 0 < r) (h₁ : a^2 + n*r^2 = b^2) (h₂ : b^2 + n*r^2 = c^2) :
    CongruentNumber.congruentNumber n := by
  have hr' : (r : ℚ) ≠ 0 := by positivity
  have he : (a : ℚ)^2 + n*(r : ℚ)^2 = (b : ℚ)^2 := by exact_mod_cast h₁
  have hf : (b : ℚ)^2 + n*(r : ℚ)^2 = (c : ℚ)^2 := by exact_mod_cast h₂
  refine ⟨((c : ℚ) - a) / r, ((c : ℚ) + a) / r, 2 * (b : ℚ) / r, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ n hn hsq hm I hc
  have he := theta_zero h₁ hm hc
  obtain ⟨a,b,c,r,hr,ha,hb⟩ := h₂ n hn hsq hm (fun h => unsigned_test h₃ h he) he
  exact congruent_of_progression hr ha hb

end OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H3_R1
