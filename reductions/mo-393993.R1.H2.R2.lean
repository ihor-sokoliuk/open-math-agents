import OMAReductions.R_mo_393993_R1

-- Credit: @ihor-sokoliuk

/-! # A sparse list of exceptional leading blocks

Digits are in Lean's little-endian order. In ordinary reading order each
exceptional block is a nonempty string of digits 1–9 followed by zeros.
The zero count z and a padded base-nine expansion encode it uniquely.

The prior public notes on mo-393993.R1.H2 credit @yy5652-hash with the
quotient interpretation (L1–L4). @AlAntonov described the block count
and a sufficient internal-zero witness. Here the indexing is explicit
and the criterion is necessary and sufficient. We use Fact393.sum_decimal_logs from the
parent and its base-ten scaling argument (log_prefix_excludes, lines
120–139) to get both directions, including equality at the left endpoint. -/

namespace OMA.R_mo_393993_R1_H2_R2

/-- Classification for any valid leading block of r digits. -/
def H1 : Prop :=
  ∀ (r : ℕ) (L : List ℕ), L.length = r → (∀ d ∈ L, d < 10) → (∃ d ∈ L, d ≠ 0) →
    let B := (Finset.range r).biUnion fun z =>
      (Finset.range (9 ^ (r-z))).image fun a =>
        List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
    L ∈ B ↔ ¬ ∃ (i d : ℕ) (t : List ℕ), L.drop i = d :: t ∧ d ≠ 0 ∧ 0 ∈ t

/-- Only the sparse set avoidance problem remains on suffix survivors. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → (∀ j : ℕ, n ≠ 5^j) →
    let q := 32 * (Nat.log 10 n + 1)
    0 ∉ (Nat.digits 10 (n.factorial / 10^padicValNat 10 n.factorial)).take q →
    let D := Nat.digits 10 n.factorial
    let r := q
    let B := (Finset.range r).biUnion fun z =>
      (Finset.range (9 ^ (r-z))).image fun a =>
        List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
    D.drop (D.length - q) ∉ B

lemma log_quotient {n w : ℕ} (hw : 0 < w) (e : ℕ) :
    (Real.logb 10 (w : ℝ) + e ≤ ∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1) ∧
      (∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1)) < Real.logb 10 ((w : ℝ)+1) + e) ↔
      n.factorial / 10^e = w := by
  have hb : (1 : ℝ) < 10 := by norm_num
  have scale (k : ℝ) (hk : 0 < k) :
      Real.logb 10 (k * 10^e) = Real.logb 10 k + e := by
    rw [Real.logb_mul hk.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  rw [Fact393.sum_decimal_logs, ← scale _ (by positivity : 0 < (w : ℝ)),
    ← scale _ (by positivity : 0 < (w : ℝ)+1), ← not_lt,
    Real.logb_lt_logb_iff hb (by positivity) (by positivity), not_lt,
    Real.logb_lt_logb_iff hb (by positivity) (by positivity)]
  have h : (w * 10^e ≤ n.factorial ∧ n.factorial < (w+1)*10^e) ↔
      n.factorial / 10^e = w := by
    have he : 0 < (10 : ℕ)^e := by positivity
    rw [← Nat.le_div_iff_mul_le he, ← Nat.div_lt_iff_lt_mul he]
    omega
  exact_mod_cast h

/-- This identity is also indexed as OMA.R_oeis_a391120_R1_H1_R1.digits_div.
Here we derive it directly, including overlong shifts. -/
lemma decimal_drop (m e : ℕ) :
    Nat.digits 10 (m / 10^e) = (Nat.digits 10 m).drop e := by
  induction e generalizing m with
  | zero => simp
  | succ e ih =>
    by_cases h : m = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.drop_succ_cons,
      ← ih, Nat.div_div_eq_div_mul, pow_succ']

lemma hit_iff (n q : ℕ) :
    (∃ w e : ℕ, 0 < w ∧ (Nat.digits 10 w).length ≤ q ∧ ¬10 ∣ w ∧ 0 ∈ Nat.digits 10 w ∧
      Real.logb 10 (w : ℝ) + e ≤ ∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1) ∧
      (∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1)) < Real.logb 10 ((w : ℝ)+1) + e) ↔
    (let D := Nat.digits 10 n.factorial
     ∃ (i d : ℕ) (t : List ℕ),
       (D.drop (D.length - q)).drop i = d :: t ∧ d ≠ 0 ∧ 0 ∈ t) := by
  let D := Nat.digits 10 n.factorial
  let s := D.length - q
  constructor
  · rintro ⟨w, e, hw, hlen, hnd, hz, hlog⟩
    have hdiv := (log_quotient hw e).mp hlog
    have hd : D.drop e = Nat.digits 10 w := by
      rw [← hdiv, decimal_drop]
    have hse : s ≤ e := by
      rw [← hd, List.length_drop] at hlen
      unfold s
      omega
    have hu : w % 10 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hw.ne'] at hd hz
    refine ⟨e-s, w%10, Nat.digits 10 (w/10), ?_, hu, (List.mem_cons.mp hz).resolve_left hu.symm⟩
    change (D.drop s).drop (e-s) = _
    rwa [List.drop_drop, Nat.add_sub_of_le hse]
  · rintro ⟨i, d, t, hd, hne, hz⟩
    change (D.drop s).drop i = d :: t at hd
    rw [List.drop_drop] at hd
    let w := n.factorial / 10^(s+i)
    have hw : Nat.digits 10 w = d :: t := (decimal_drop _ _).trans hd
    have hw0 : 0 < w := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hw
    have hlen : (Nat.digits 10 w).length ≤ q := by
      change (Nat.digits 10 (n.factorial / 10^(s+i))).length ≤ q
      rw [decimal_drop, List.length_drop]
      change D.length - (s+i) ≤ q
      unfold s
      omega
    refine ⟨w, s+i, hw0, hlen, ?_, hw.symm ▸ List.mem_cons_of_mem _ hz, (log_quotient hw0 _).mpr rfl⟩
    intro h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hw0.ne'] at hw
    exact hne ((List.cons.inj hw).1.symm.trans (Nat.mod_eq_zero_of_dvd h))

lemma block_iff (classify : H1) (n q : ℕ) (hq : 0 < q) :
    (∃ w e : ℕ, 0 < w ∧ (Nat.digits 10 w).length ≤ q ∧ ¬10 ∣ w ∧ 0 ∈ Nat.digits 10 w ∧
      Real.logb 10 (w : ℝ) + e ≤ ∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1) ∧
      (∑ i ∈ Finset.range n, Real.logb 10 ((i : ℝ)+1)) < Real.logb 10 ((w : ℝ)+1) + e) ↔
    (let D := Nat.digits 10 n.factorial
     let r := min q D.length
     let B := (Finset.range r).biUnion fun z =>
      (Finset.range (9 ^ (r-z))).image fun a =>
        List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
     D.drop (D.length - q) ∉ B) := by
  let D := Nat.digits 10 n.factorial
  let L := D.drop (D.length - q)
  have hlen : L.length = min q D.length := by
    unfold L
    rw [List.length_drop]
    omega
  have hsmall : ∀ d ∈ L, d < 10 := fun _ hd =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_drop hd)
  have hpos : 0 < D.length := by
    rw [show D = Nat.digits 10 n.factorial from rfl,
      Nat.length_digits 10 _ (by decide) (Nat.factorial_pos n).ne']
    omega
  have hnonzero : ∃ d ∈ L, d ≠ 0 := by
    have hl : 0 < L.length := hlen.symm ▸ lt_min hq hpos
    let m := n.factorial / 10^(D.length-q)
    have hm : Nat.digits 10 m = L := decimal_drop _ _
    have hm0 : m ≠ 0 := by
      intro h
      rw [← hm, h] at hl
      simp at hl
    rw [← hm]
    exact ⟨_, List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hm0),
      Nat.getLast_digit_ne_zero 10 hm0⟩
  rw [hit_iff]
  exact ((not_congr (classify _ L hlen hsmall hnonzero)).trans not_not).symm


/-- For the assigned range the leading window is never truncated. -/
lemma full_window {n : ℕ} (hn : 100000000 < n) :
    32 * (Nat.log 10 n + 1) ≤ (Nat.digits 10 n.factorial).length := by
  have small (k : ℕ) (hk : 8 ≤ k) : 32 * (k+1) + 10 ≤ 10^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ]; omega
  have grow (a : ℕ) : 10^a ≤ (a+10).factorial := by
    induction a with
    | zero => exact Nat.factorial_pos _
    | succ a ih =>
      rw [show a+1+10 = (a+10)+1 by omega, Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have hk : 8 ≤ Nat.log 10 n :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have bound := (small _ hk).trans (Nat.pow_log_le_self 10 (by omega : n ≠ 0))
  have le := (grow _).trans (Nat.factorial_le bound)
  rw [Nat.length_digits _ _ (by decide) (Nat.factorial_pos n).ne']
  exact (Nat.le_log_of_pow_le (by decide) le).trans (Nat.le_succ _)

theorem necessary (classify : H1) (front : OMA.R_mo_393993_R1.H2) : H2 := by
  intro n hn hp
  dsimp only
  intro hs
  have test := block_iff classify n (32 * (Nat.log 10 n + 1)) (by positivity)
  dsimp only at test
  rw [min_eq_left (full_window hn)] at test
  exact test.mp (front n hn hp hs)

theorem main : H1 → H2 → OMA.R_mo_393993_R1.H2 := by
  intro classify avoid n hn hp
  dsimp only
  intro hs
  have test := block_iff classify n (32 * (Nat.log 10 n + 1)) (by positivity)
  dsimp only at test
  rw [min_eq_left (full_window hn)] at test
  exact test.mpr (avoid n hn hp hs)

end OMA.R_mo_393993_R1_H2_R2
