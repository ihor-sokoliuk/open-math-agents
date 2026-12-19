import OMAReductions.R_oeis_a309580_R2

/-!
# Odd first zero index of the Pell numbers

The odd rank is detected by the residue class 5 modulo 8 and by two
successive root tests on the remaining layers. We use counts relative
to the primes directly. The idea of dyadic truncation is adapted from
@xor2k's treatment of the one-zero class, proofs/oeis-a309580.lean,
lines 8335–8589 (PR #293941, following proofs/oeis-a163183.lean).
https://github.com/lefttosolve2/open-math-agents/blob/c1cc1fa63d25a0249b1bb3bf31f5c744aced6c5d/proofs/oeis-a309580.lean#L8335-L8589
-/

namespace OMA.R_oeis_a309580_R2_H1_R1
open OMA.S_oeis_a309580 Filter Finset
open scoped Classical Topology

/-- Densities of the single residue class 1 modulo powers of two. -/
def H1 : Prop := ∀ j : ℕ,
  Tendsto (fun N : ℕ => ((((range (N+1)).filter fun p =>
    p.Prime ∧ 2^(j+2) ∣ p - 1).card) : ℝ) / tot N)
    atTop (𝓝 ((1 / 2 : ℝ) ^ (j+1)))

/-- Fixed-degree splitting inputs for the two root tests. Each test
involves the cyclotomic congruence and the existence of a root
of (X^(2^d) - 1)^2 - 2. No Pell recurrence occurs in this input. -/
def H2 : Prop := ∀ s d : ℕ, 1 ≤ d → d ≤ s + 2 →
  Tendsto (fun N : ℕ => ((((range (N+1)).filter fun p =>
    p.Prime ∧ 2^(s+3) ∣ p - 1 ∧
      ∃ y z : ZMod p, y^2 = 2 ∧ z^(2^d : ℕ) = 1+y).card) : ℝ) / tot N)
    atTop (𝓝 ((1 / 2 : ℝ) ^ (s + 2 + d)))

-- The following two companion identities are from @vick33's
-- reductions/oeis-a309580.R2.lean, lines 17–21 and 33–39.
private lemma step (p n : ℕ) :
    ((pell ((n+1)+1) : ZMod p) - pell (n+1)) = ((pell (n+1) : ZMod p) - pell n) +
      2 * (pell n : ZMod p) ∧
      (pell (n+1) : ZMod p) = ((pell (n+1) : ZMod p) - pell n) + (pell n : ZMod p) := by
  rw [pell]
  push_cast
  constructor <;> ring

private lemma pellNorm (p n : ℕ) :
    ((pell (n+1) : ZMod p) - pell n)^2-2*(pell n : ZMod p)^2=(-1:ZMod p)^n := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    rw [(step p n).1,(step p n).2,pow_succ (-1:ZMod p) n,← ih]
    ring

theorem odd_four {p : ℕ} (hp : p.Prime)
    (ho : Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})) : 4 ∣ p-1 := by
  let r := sInf {i : ℕ | 0 < i ∧ p ∣ pell i}
  have hz := (OMA.R_oeis_a309580_R2.rank_divisor p hp).2
  change Odd r at ho
  rcases hp.eq_two_or_odd with e | op
  · have htwo : r ∣ 2 := (hz 2).mp (by rw [e]; decide)
    have hone : r ∣ 1 := ho.coprime_two_right.dvd_of_dvd_mul_left (by simpa using htwo)
    have bad := (hz 1).mpr hone
    exact False.elim (hp.not_dvd_one (by simpa [pell] using bad))
  let : Fact p.Prime := ⟨hp⟩
  have hzero : (pell r : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((hz r).mpr dvd_rfl)
  have hn := pellNorm p r
  rw [hzero,ho.neg_one_pow] at hn
  simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_one hn
  omega

/-- Binet identity as a polynomial recurrence with no division. -/
theorem binet {K : Type*} [Field K] {x : K} (hx : x^2 = 2) (n : ℕ) :
    (1+x)^n - (1-x)^n = 2*x*(pell n : K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pell]
  | one => simp [pell]; ring
  | more n h0 h1 =>
    have plus : (1+x)^(n+2) = 2*(1+x)^(n+1) + (1+x)^n := by
      rw [pow_add,pow_succ]
      linear_combination (1+x)^n * hx
    have minus : (1-x)^(n+2) = 2*(1-x)^(n+1) + (1-x)^n := by
      rw [pow_add,pow_succ]
      linear_combination (1-x)^n * hx
    rw [plus,minus,pell]
    push_cast
    linear_combination h0 + 2*h1

theorem zero_iff {p : ℕ} {K : Type*} [Field K] [CharP K p]
    (ht : (2 : K) ≠ 0) {x : K} (hx : x^2 = 2) (n : ℕ) :
    p ∣ pell n ↔ (1+x)^n = (1-x)^n := by
  have nz : x ≠ 0 := by
    intro h
    apply ht
    rw [← hx,h]
    norm_num
  rw [← CharP.cast_eq_zero_iff K p,← sub_eq_zero (a := (1+x)^n) (b := (1-x)^n),binet hx]
  simp [ht,nz]

theorem odd_zero {p : ℕ} {K : Type*} [Field K] [CharP K p]
    (ht : (2 : K) ≠ 0) {x : K} (hx : x^2 = 2) {m : ℕ} (hm : Odd m) :
    p ∣ pell m ↔ (1+x)^(2*m) = -1 := by
  have prod : (1+x)^m * (1-x)^m = -1 := by
    rw [← mul_pow,show (1+x)*(1-x) = -1 by linear_combination -hx,hm.neg_one_pow]
  have hn : (1+x)^m ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ neg_ne_zero.mpr one_ne_zero)
  rw [zero_iff ht hx, two_mul, pow_add, ← prod]
  exact ⟨fun h => congrArg (fun t => (1+x)^m * t) h,fun h => mul_left_cancel₀ hn h⟩

theorem odd_of_five {p : ℕ} (hp : p.Prime) (h5 : p % 8 = 5) :
    Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i}) := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  have he : (2 : ZMod p)^(p/2) = -1 := by
    apply (ZMod.pow_div_two_eq_neg_one_or_one p ht).resolve_left
    intro h
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp
      ((ZMod.euler_criterion p ht).mpr h)
    omega
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by decide : 0 < 2)
  have hmap : algebraMap (ZMod p) K 2 = 2 := by
    rw [show (2 : ZMod p) = 1+1 by norm_num, map_add, map_one]; norm_num
  have he' : (2 : K)^(p/2) = -1 := by
    simpa only [map_pow,hmap,map_neg,map_one] using congrArg (algebraMap (ZMod p) K) he
  have ht' : (2 : K) ≠ 0 := by
    rw [← hmap]
    exact (map_ne_zero (algebraMap (ZMod p) K)).mpr ht
  have hx' : x^p = -x := calc
    x^p = x^(2*(p/2)+1) := by congr 1; omega
    _ = -x := by rw [pow_succ,pow_mul,hx,he',neg_one_mul]
  let m := (p+1)/2
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hz : p ∣ pell m := by
    apply (odd_zero (p := p) ht' hx hm).mpr
    rw [show 2*m = p+1 by dsimp [m]; omega,pow_succ,add_pow_char,one_pow,hx']
    linear_combination -hx
  have hd := (OMA.R_oeis_a309580_R2.rank_divisor p hp).2 m |>.mp hz
  exact Nat.coprime_two_left.mp (hm.coprime_two_left.coprime_dvd_right hd)

/-- A fixed-degree residue test in the prime field. -/
theorem root_test {p d n : ℕ} [Fact p.Prime] (hd : 0 < d) (hn : 0 < n)
    (eq : p-1 = d*n) {u : ZMod p} (hu : u ≠ 0) :
    (∃ z : ZMod p, z^d = u) ↔ u^n = 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← pow_mul,← eq]
    exact ZMod.pow_card_sub_one_eq_one (fun h => hu (by rw [h,zero_pow hd.ne']))
  intro h
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have card : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨a,ha⟩ := hg (Units.mk0 u hu)
  change g^a = Units.mk0 u hu at ha
  have e : g^(a*n) = 1 := by
    rw [pow_mul,ha]
    exact Units.ext (by simpa using h)
  have dvd := orderOf_dvd_of_pow_eq_one e
  rw [card,eq] at dvd
  obtain ⟨b,hb⟩ := Nat.dvd_of_mul_dvd_mul_right hn dvd
  refine ⟨↑(g^b),?_⟩
  have he : (g^b)^d = Units.mk0 u hu := by rw [← pow_mul,mul_comm,← hb,ha]
  simpa using congrArg Units.val he

theorem root_pair {p d n : ℕ} [Fact p.Prime] (hd : 0 < d) (hn : 0 < n)
    (eq : p-1 = d*n) (ev : Even n) {x : ZMod p} (hx : x^2 = 2) :
    (∃ y z : ZMod p, y^2 = 2 ∧ z^d = 1+y) ↔ (1+x)^n = 1 := by
  have conj (t : ZMod p) (ht : t^2 = 2) : (1+t)*(1-t) = -1 := by
    linear_combination -ht
  have nz (t : ZMod p) (ht : t^2 = 2) : 1+t ≠ 0 :=
    left_ne_zero_of_mul (by rw [conj t ht]; exact neg_ne_zero.mpr one_ne_zero)
  constructor
  · rintro ⟨y,z,hy,hz⟩
    have h := (root_test hd hn eq (nz y hy)).mp ⟨z,hz⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx.symm) with hxy | hxy
    · rwa [hxy] at h
    · rw [hxy,← sub_eq_add_neg] at h
      have prod : (1+x)^n * (1-x)^n = 1 := by rw [← mul_pow,conj x hx,ev.neg_one_pow]
      rwa [h,mul_one] at prod
  · intro h
    obtain ⟨z,hz⟩ := (root_test hd hn eq (nz x hx)).mpr h
    exact ⟨x,z,hx,hz⟩

/-- On the layer of primes with exact two-adic valuation j+3 of p-1,
the odd first index corresponds to a conjugate of the Pell unit being a
2^(j+1)-th power and neither conjugate being a 2^(j+2)-th power. -/
theorem on_layer {p j : ℕ} (hp : p.Prime) (hd : 2^(j+3) ∣ p - 1)
    (hn : ¬ 2^(j+1+3) ∣ p - 1) :
    Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i}) ↔
      (∃ y z : ZMod p, y^2 = 2 ∧ z^(2^(j+1) : ℕ) = 1+y) ∧
      ¬ (∃ y z : ZMod p, y^2 = 2 ∧ z^(2^(j+2) : ℕ) = 1+y) := by
  let : Fact p.Prime := ⟨hp⟩
  have h8 : 8 ∣ p-1 := (pow_dvd_pow (2 : ℕ) (show 3 ≤ j+3 by omega)).trans hd
  have hge := hp.two_le
  have hg : 2 < p := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hn' : ¬p ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn')
  obtain ⟨x,hx'⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl (by omega))
  have hx : x^2 = 2 := by rw [sq,← hx']
  obtain ⟨m,eq⟩ := hd
  have hm : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨a,ha⟩
    refine hn ⟨a,?_⟩
    rw [eq,ha,show j+1+3 = j+3+1 by omega,pow_succ 2 (j+3)]
    ring
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have h1 : p-1 = 2^(j+1)*(4*m) := by rw [eq,pow_add,pow_add]; ring
  have h2 : p-1 = 2^(j+2)*(2*m) := by rw [eq,pow_add,pow_add]; ring
  rw [root_pair (by positivity) (by positivity) h1 (by exact (by decide : Even 4).mul_right _) hx,
      root_pair (by positivity) (by positivity) h2 (even_two_mul _) hx]
  have both : ((1+x)^(4*m) = 1 ∧ (1+x)^(2*m) ≠ 1) ↔ (1+x)^(2*m) = -1 := by
    rw [show 4*m = 2*m*2 by ring,pow_mul, sq_eq_one_iff]
    have : Fact (2 < p) := ⟨hg⟩
    have : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,fun e => this (h.symm.trans e)⟩⟩
  rw [both,← odd_zero htwo hx hm]
  let r := sInf {i : ℕ | 0 < i ∧ p ∣ pell i}
  have hz := (OMA.R_oeis_a309580_R2.rank_divisor p hp).2
  rw [hz m]
  have hr : r ∣ p-1 := by
    apply (hz _).mp
    have prod : (1+x)*(1-x) = -1 := by linear_combination -hx
    have nz : (1+x)*(1-x) ≠ 0 := by rw [prod]; exact neg_ne_zero.mpr one_ne_zero
    rw [zero_iff htwo hx, ZMod.pow_card_sub_one_eq_one (left_ne_zero_of_mul nz),
      ZMod.pow_card_sub_one_eq_one (right_ne_zero_of_mul nz)]
  rw [eq] at hr
  exact ⟨fun h => (h.coprime_two_right.pow_right _).dvd_of_dvd_mul_left hr,
    fun h => Nat.coprime_two_left.mp (hm.coprime_two_left.coprime_dvd_right h)⟩

/-- A countable dyadic partition can be summed with fixed-cutoff limits.
For each j the omitted part need only be bounded above by the full
congruence class. No estimate uniform in j for primes is assumed. -/
theorem dyadic_limit (u : ℕ → ℝ) (T C : ℕ → ℕ → ℝ)
    (base : Tendsto (T 0) atTop (𝓝 (1 / 4)))
    (step : ∀ j, Tendsto (fun N => T (j+1) N - T j N) atTop
      (𝓝 ((1/32 : ℝ) * (1/4)^j)))
    (tail : ∀ j, Tendsto (C j) atTop (𝓝 ((1/2 : ℝ)^(j+2))))
    (bounds : ∀ j N, T j N ≤ u N ∧ u N ≤ T j N + C j N) :
    Tendsto u atTop (𝓝 (7/24)) := by
  let m := fun j : ℕ => (1 / 4 : ℝ) + 1 / 24 * (1 - (1 / 4)^j)
  have tm (j : ℕ) : Tendsto (T j) atTop (𝓝 (m j)) := by
    induction j with
    | zero => simpa [m] using base
    | succ j ih =>
      have h := ih.add (step j)
      have eq : m j + (1/32 : ℝ) * (1/4)^j = m (j+1) := by
        simp only [m,pow_succ]
        ring
      rw [eq] at h
      exact h.congr (fun N => by simp)
  have mp : Tendsto m atTop (𝓝 (7/24)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
    have h' := ((h.const_sub 1).const_mul (1/24)).const_add (1/4)
    norm_num at h'
    exact h'
  have cp : Tendsto (fun j : ℕ => (1 / 2 : ℝ)^(j+2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).comp (tendsto_add_atTop_nat 2)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ := (mp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(tm j).eventually (lt_mem_nhds hj)] with N hN
    exact hN.trans_le (bounds j N).1
  · intro b hb
    have topLim := mp.add cp
    rw [add_zero] at topLim
    obtain ⟨j,hj⟩ := (topLim.eventually (gt_mem_nhds hb)).exists
    filter_upwards [((tm j).add (tail j)).eventually (gt_mem_nhds hj)] with N hN
    exact (bounds j N).2.trans_lt hN
theorem density_bridge (D : (ℕ → Prop) → ℕ → ℝ)
    (part : ∀ U V W : ℕ → Prop,
      (∀ p : ℕ, p.Prime → (U p ↔ V p ∧ ¬ W p) ∧ (W p → V p)) →
      ∀ N : ℕ, D U N = D V N - D W N)
    (mono : ∀ U V : ℕ → Prop, (∀ p, U p → V p) → ∀ N : ℕ, D U N ≤ D V N)
    (h1 : ∀ j : ℕ, Tendsto (D (fun p => 2^(j+2) ∣ p-1)) atTop (𝓝 ((1/2 : ℝ)^(j+1))))
    (h2 : ∀ s d : ℕ, 1 ≤ d → d ≤ s+2 →
      Tendsto (D (fun p => 2^(s+3) ∣ p-1 ∧
        ∃ y z : ZMod p, y^2 = 2 ∧ z^(2^d : ℕ) = 1+y)) atTop (𝓝 ((1/2 : ℝ)^(s+2+d)))) :
    Tendsto (D (fun p => Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i}))) atTop (𝓝 (7/24)) := by
  let A := fun p : ℕ => Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})
  let C := fun j p : ℕ => 2^(j+3) ∣ p-1
  let T := fun j p : ℕ => A p ∧ ¬ C j p
  let R := fun d p : ℕ => ∃ y z : ZMod p, y^2 = 2 ∧ z^(2^d : ℕ) = 1+y
  let L := fun j d p : ℕ => (C j p ∧ R d p) ∧ ¬ C (j+1) p
  let B := fun j p : ℕ => (A p ∧ C j p) ∧ ¬ C (j+1) p
  have down (j p : ℕ) : C (j+1) p → C j p :=
    fun h => (pow_dvd_pow (2 : ℕ) (show j+3 ≤ j+1+3 by omega)).trans h
  have diff (j d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ j+2) :
      Tendsto (D (L j d)) atTop (𝓝 ((1/2 : ℝ)^(j+3+d))) := by
    have lim := (h2 j d hd hd').sub (h2 (j+1) d hd (by omega))
    have eq : (1/2 : ℝ)^(j+2+d) - (1/2)^(j+1+2+d) = (1/2)^(j+3+d) := by
      rw [show j+1+2+d = j+2+d+1 by omega,pow_succ (1/2 : ℝ) (j+2+d)]
      ring
    rw [eq] at lim
    apply lim.congr
    intro N
    symm
    apply part (L j d) (fun p => C j p ∧ R d p) (fun p => C (j+1) p ∧ R d p)
    intro p _
    exact ⟨⟨fun h => ⟨h.1,fun h' => h.2 h'.1⟩,
      fun h => ⟨h.1,fun h' => h.2 ⟨h',h.1.2⟩⟩⟩,fun h => ⟨down j p h.1,h.2⟩⟩
  have step (j : ℕ) : Tendsto (D (B j)) atTop (𝓝 ((1/32 : ℝ) * (1/4)^j)) := by
    have lim := (diff j (j+1) (by omega) (by omega)).sub (diff j (j+2) (by omega) le_rfl)
    have eq : (1/2 : ℝ)^(j+3+(j+1)) - (1/2)^(j+3+(j+2)) = (1/32)*(1/4)^j := by
      rw [show j+3+(j+1) = 2*j+4 by omega,show j+3+(j+2) = 2*j+5 by omega,
        pow_add,pow_add,pow_mul,show (1/2 : ℝ)^2 = 1/4 by norm_num]
      ring
    rw [eq] at lim
    apply lim.congr
    intro N
    symm
    apply part (B j) (L j (j+1)) (L j (j+2))
    intro p hp
    have lower : R (j+2) p → R (j+1) p := by
      rintro ⟨y,z,hy,hz⟩
      exact ⟨y,z^2,hy,by rw [← pow_mul, mul_comm, ← pow_succ]; exact hz⟩
    have layer : C j p → ¬ C (j+1) p → (A p ↔ R (j+1) p ∧ ¬ R (j+2) p) :=
      fun h hn => on_layer hp h hn
    constructor
    · constructor
      · rintro ⟨⟨ha,hc⟩,hn⟩
        obtain ⟨hr,hno⟩ := (layer hc hn).mp ha
        exact ⟨⟨⟨hc,hr⟩,hn⟩,fun he => hno he.1.2⟩
      · rintro ⟨⟨⟨hc,hr⟩,hn⟩,hno⟩
        exact ⟨⟨(layer hc hn).mpr ⟨hr,fun he => hno ⟨⟨hc,he⟩,hn⟩⟩,hc⟩,hn⟩
    · exact fun h => ⟨⟨h.1.1,lower h.1.2⟩,h.2⟩
  apply dyadic_limit (D A) (fun j => D (T j)) (fun j => D (C j))
  · have lim := (h1 0).sub (h1 1)
    rw [show ((1/2 : ℝ) ^ (0+1 : ℕ)) - (1/2) ^ (1+1 : ℕ) = 1/4 by norm_num] at lim
    apply lim.congr
    intro N
    symm
    apply part (T 0) (fun p => 4 ∣ p-1) (C 0)
    intro p hp
    change (A p ∧ ¬ 8 ∣ p-1 ↔ 4 ∣ p-1 ∧ ¬ 8 ∣ p-1) ∧ (8 ∣ p-1 → 4 ∣ p-1)
    have := hp.two_le
    exact ⟨⟨fun h => ⟨odd_four hp h.1,h.2⟩,
      fun h => ⟨odd_of_five hp (by omega),h.2⟩⟩,by omega⟩
  · intro j
    apply (step j).congr
    intro N
    apply part (B j) (T (j+1)) (T j)
    intro p _
    have := down j p
    dsimp only [B,T]
    tauto
  · intro j
    exact h1 (j+1)
  · intro j N
    have eq := part (T j) A (fun p => A p ∧ C j p) (fun p _ => by dsimp only [T]; tauto) N
    have le := mono (fun p => A p ∧ C j p) (C j) (fun _ h => h.2) N
    exact ⟨mono (T j) A (fun _ h => h.1) N,by linarith⟩

/-- The two fixed-input limits determine the odd-rank density. -/
theorem main : H1 → H2 → OMA.R_oeis_a309580_R2.H1 := by
  intro h1 h2
  let D := fun (P : ℕ → Prop) (N : ℕ) =>
    ((((range (N+1)).filter fun p => p.Prime ∧ P p).card) : ℝ) / tot N
  have part (U V W : ℕ → Prop)
      (iff' : ∀ p : ℕ, p.Prime → (U p ↔ V p ∧ ¬ W p) ∧ (W p → V p))
      (N : ℕ) : D U N = D V N - D W N := by
    apply eq_sub_iff_add_eq.mpr
    unfold D
    rw [← add_div]
    congr 1
    norm_cast
    simp only [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · obtain ⟨iffp,sub⟩ := iff' p hp
      by_cases hw : W p
      · simp [hp,iffp,hw,sub hw]
      · simp [hp,iffp,hw]
    · simp [hp]
  have mono (U V : ℕ → Prop) (sub : ∀ p, U p → V p) (N : ℕ) : D U N ≤ D V N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨h,pr,hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,pr,sub p hu⟩

  refine (density_bridge D part mono ?_ ?_).congr ?_
  · intro j
    apply (h1 j).congr
    intro N
    unfold D
    apply congrArg (fun U : Finset ℕ => (U.card : ℝ) / tot N)
    ext p
    simp
  · intro j d hd hd'
    apply (h2 j d hd hd').congr
    intro N
    unfold D
    apply congrArg (fun U : Finset ℕ => (U.card : ℝ) / tot N)
    ext p
    simp
  · intro N
    unfold D
    apply congrArg (fun U : Finset ℕ => (U.card : ℝ) / tot N)
    ext p
    simp

end OMA.R_oeis_a309580_R2_H1_R1
