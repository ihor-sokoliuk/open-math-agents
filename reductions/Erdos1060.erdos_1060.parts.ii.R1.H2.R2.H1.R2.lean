import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2

/-!
# Removing large primes from the powerful core

Write F(k) = k σ(k). If a powerful core c has a prime p with p⁸ ≥ n,
peeling off q = p^vₚ(c) divides both the label and target by F(q).
Since F(q) ≥ q² ≥ p⁴, the new target is at most √n. At most eight
base primes and eight exponents can occur. Multiplication by F(q)
recovers the original label within each branch, so summing counts does
not charge the number of witnesses for a label. Iterating the resulting
constant-branching estimate preserves polynomial growth in log n.

H1 concerns targets with all prime factors below the eighth root.
H2 concerns the complementary targets but counts only labels admitting
a powerful core with all its prime factors below the eighth root.
-/

-- Credit: @ihor-sokoliuk
namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R2
open Nat ArithmeticFunction Finset Filter
open scoped Classical

def H1 : Prop := let f := fun k : ℕ => k * sigma 1 k
  ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
    (∀ p ∈ n.primeFactors, p^8 < n) →
    (((n.divisors.filter fun t => ∃ c b : ℕ,
      ((∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ Squarefree b ∧ c.Coprime b ∧
        f c = t ∧ t * f b = n)).card : ℕ) : ℝ) ≤ (Real.log n)^a

def H2 : Prop := let f := fun k : ℕ => k * sigma 1 k
  ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
    (∃ p ∈ n.primeFactors, n ≤ p^8) →
    (((n.divisors.filter fun t => ∃ c b : ℕ,
      ((∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ Squarefree b ∧ c.Coprime b ∧
        f c = t ∧ t * f b = n) ∧ ∀ p ∈ c.primeFactors, p^8 < n).card : ℕ) : ℝ) ≤ (Real.log n)^a

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2.H1 := by
  classical
  intro one two
  let F (c : ℕ) := c * sigma 1 c
  let Powerful (c : ℕ) : Prop := ∀ p ∈ c.primeFactors, p^2 ∣ c
  let Witness (n t c b : ℕ) : Prop :=
    Powerful c ∧ Squarefree b ∧ c.Coprime b ∧ F c = t ∧ t * F b = n
  let layer (n j : ℕ) : Finset ℕ := by
    classical
    exact n.divisors.filter fun t => ∃ c b, Witness n t c b ∧ j ≤ c.primeFactors.card
  let atoms (n : ℕ) : Finset (ℕ × ℕ) := by
    classical
    exact (n.primeFactors ×ˢ n.divisors).filter fun a => (∃ e : ℕ, 2 ≤ e ∧ a.2 = a.1 ^ e) ∧ F a.2 ∣ n
  have F_ne {m : ℕ} (hm : m ≠ 0) : F m ≠ 0 := Nat.mul_ne_zero hm (sigma_pos 1 m hm).ne'
  have F_mul {x y : ℕ} (h : x.Coprime y) : F (x*y) = F x * F y := by
    unfold F
    rw [isMultiplicative_sigma.map_mul_of_coprime h]
    ring
  have witness_nz {n t c b} (hn : n ≠ 0) (h : Witness n t c b) :
      c ≠ 0 ∧ b ≠ 0 := by
    rcases h with ⟨_,_,_,rfl,rfl⟩
    constructor <;> rintro rfl <;> simp [F] at hn
  have mem_layer_of_witness {n t c b j} (hn : n ≠ 0) (h : Witness n t c b)
      (hj : j ≤ c.primeFactors.card) : t ∈ layer n j := by
    classical
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨F b,h.2.2.2.2.symm⟩,hn⟩,c,b,h,hj⟩
  have peel {n t c b p : ℕ} (hn : n ≠ 0) (h : Witness n t c b) (hpc : p ∈ c.primeFactors) :
      let q := p ^ c.factorization p
      let d := c / q
      (p,q) ∈ atoms n ∧ F q * F d = t ∧ Witness (n/F q) (F d) d b ∧
        c.primeFactors.card ≤ d.primeFactors.card + 1 := by
    classical
    let q := p ^ c.factorization p
    let d := c / q
    have hp := Nat.prime_of_mem_primeFactors hpc
    have hc := (witness_nz hn h).1
    have split : q*d = c := Nat.ordProj_mul_ordCompl_eq_self c p
    have cp : p.Coprime d := Nat.coprime_ordCompl hp hc
    have cop : q.Coprime d := cp.pow_left _
    have qpos : 0 < F q := Nat.pos_of_ne_zero (F_ne (pow_ne_zero _ hp.ne_zero))
    have w := h
    rcases w with ⟨power,sqb,cb,ft,fn⟩
    have fv : F q * F d = t := (F_mul cop).symm.trans ((congrArg F split).trans ft)
    have prod : F q * (F d * F b) = n := by rw [← mul_assoc,fv,fn]
    have div : n / F q = F d * F b := by rw [← prod,Nat.mul_div_cancel_left _ qpos]
    have fcdiv : F c ∣ n := ft ▸ (show t ∣ n from ⟨F b,fn.symm⟩)
    have cdiv : c ∣ n := (dvd_mul_right c (sigma 1 c)).trans fcdiv
    have qdiv : q ∣ c := ⟨d,split.symm⟩
    have ddiv : d ∣ c := ⟨q,by rw [mul_comm,split]⟩
    have md {r : ℕ} (hr : r ∈ d.primeFactors) : r ∈ c.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,(Nat.dvd_of_mem_primeFactors hr).trans ddiv,hc⟩
    have powerD : Powerful d := by
      intro r hr
      have cr : r.Coprime q := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hr) cop.symm
      exact (cr.pow_left 2).dvd_of_dvd_mul_left (split ▸ power r (md hr))
    have hd0 : d ≠ 0 := fun he => hc (by rw [← split,he,mul_zero])
    have support : c.primeFactors ⊆ insert p d.primeFactors := by
      intro r hr
      have rp := Nat.prime_of_mem_primeFactors hr
      have rd := Nat.dvd_of_mem_primeFactors hr
      rw [← split] at rd
      rcases rp.dvd_mul.mp rd with rq | rd
      · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp hp).mp (rp.dvd_of_dvd_pow rq)))
      · exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨rp,rd,hd0⟩))
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.dvd_of_mem_primeFactors hpc).trans cdiv,hn⟩, Nat.mem_divisors.mpr ⟨qdiv.trans cdiv,hn⟩⟩,
      ⟨_,(hp.pow_dvd_iff_le_factorization hc).mp (power p hpc),rfl⟩,⟨_,prod.symm⟩⟩,
      fv, ⟨powerD,sqb,Nat.Coprime.of_dvd_left ddiv cb,rfl,div.symm⟩,?_⟩
    exact (Finset.card_le_card support).trans (Finset.card_insert_le _ _)
  have zero_layer (n : ℕ) :
      layer n 0 = n.divisors.filter (fun t => ∃ c ∈ t.divisors, Powerful c ∧ F c = t ∧
        ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ F b = n/t) := by
    classical
    ext t
    change t ∈ n.divisors.filter _ ↔ _
    simp only [mem_filter]
    constructor
    · rintro ⟨ht,c,b,h,-⟩
      have hn := (Nat.mem_divisors.mp ht).2
      obtain ⟨hc,hb⟩ := witness_nz hn h
      obtain ⟨pc,sb,cb,ft,fn⟩ := h
      have nt : n/t = F b := by rw [← fn,Nat.mul_div_cancel_left _ (ft ▸ Nat.pos_of_ne_zero (F_ne hc))]
      refine ⟨ht,c,ft ▸ Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,F_ne hc⟩,pc,ft,b,?_,sb,cb,nt.symm⟩
      rw [nt]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,F_ne hb⟩
    · rintro ⟨ht,c,_,pc,ft,b,_,sb,cb,fb⟩
      exact ⟨ht,c,b,⟨pc,sb,cb,ft,by rw [fb,Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1]⟩,Nat.zero_le _⟩
  let roughPrimes (n : ℕ) := n.primeFactors.filter (fun p => n ≤ p^8)
  let roughAtoms (n : ℕ) := (atoms n).filter (fun a => n ≤ a.1^8)
  let terminal (n : ℕ) := n.divisors.filter (fun t =>
    ∃ c b, Witness n t c b ∧ ∀ p ∈ c.primeFactors, p^8 < n)
  have roughPrimes_card (n : ℕ) (hn : n ≠ 0) : (roughPrimes n).card ≤ 8 := by
    classical
    by_cases h : (roughPrimes n).Nonempty
    · let m := (roughPrimes n).min' h
      obtain ⟨hp,hm⟩ := mem_filter.mp ((roughPrimes n).min'_mem h)
      apply (Nat.pow_le_pow_iff_right (Nat.prime_of_mem_primeFactors hp).one_lt).mp
      calc
        m^(roughPrimes n).card = ∏ _p ∈ roughPrimes n, m := by simp
        _ ≤ ∏ p ∈ roughPrimes n, p := prod_le_prod' (fun p hp => min'_le _ _ hp)
        _ ≤ ∏ p ∈ n.primeFactors, p := Nat.le_of_dvd (Finset.prod_pos (fun p hp =>
          (Nat.prime_of_mem_primeFactors hp).pos)) (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd
        _ ≤ m^8 := hm
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have roughAtoms_card (n : ℕ) (hn : n ≠ 0) : (roughAtoms n).card ≤ 64 := by
    classical
    let tags := roughPrimes n ×ˢ Icc 1 8
    have sub : roughAtoms n ⊆ tags.image (fun a : ℕ × ℕ => (a.1,a.1^a.2)) := by
      rintro ⟨p,q⟩ h
      obtain ⟨ha,hp⟩ := mem_filter.mp h
      obtain ⟨mem,⟨e,he,heq⟩,_⟩ := mem_filter.mp ha
      obtain ⟨prime,qdiv⟩ := mem_product.mp mem
      change q = p^e at heq
      change n ≤ p^8 at hp
      have qe := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp qdiv).1).trans hp
      rw [heq] at qe
      have eb := (Nat.pow_le_pow_iff_right (Nat.prime_of_mem_primeFactors prime).one_lt).mp qe
      exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_filter.mpr ⟨prime,hp⟩,mem_Icc.mpr ⟨by omega,eb⟩⟩,by simp [heq]⟩
    apply (card_le_card sub).trans (Finset.card_image_le.trans ?_)
    dsimp only [tags]
    rw [card_product]
    have := roughPrimes_card n hn
    simp [Nat.card_Icc]
    omega
  have shrink {n : ℕ} (hn : n ≠ 0) {a : ℕ × ℕ} (h : a ∈ roughAtoms n) :
      0 < n/F a.2 ∧ (n/F a.2)^2 ≤ n := by
    obtain ⟨ha,hp⟩ := mem_filter.mp h
    obtain ⟨mem,⟨e,he,heq⟩,div⟩ := mem_filter.mp ha
    have prime := Nat.prime_of_mem_primeFactors (mem_product.mp mem).1
    have q0 : a.2 ≠ 0 := heq ▸ pow_ne_zero _ prime.ne_zero
    have sigmaGe : a.2 ≤ sigma 1 a.2 := by
      rw [sigma_one_apply]
      exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl,q0⟩)
    have qlarge : a.1^2 ≤ a.2 := heq ▸ Nat.pow_le_pow_right prime.pos he
    have flarge : a.1^4 ≤ F a.2 := by unfold F; nlinarith [Nat.mul_le_mul qlarge (qlarge.trans sigmaGe)]
    have big : n ≤ (F a.2)^2 := hp.trans (by simpa only [← pow_mul] using Nat.pow_le_pow_left flarge 2)
    have fpos := Nat.pos_of_ne_zero (F_ne q0)
    have cancel := Nat.div_mul_cancel div
    have residual : n/F a.2 ≤ F a.2 := by nlinarith
    exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) div) fpos,by nlinarith [Nat.mul_le_mul_left (n/F a.2) residual]⟩
  have split_count {n : ℕ} (hn : n ≠ 0) :
      (layer n 0).card ≤ (terminal n).card + ∑ a ∈ roughAtoms n, (layer (n/F a.2) 0).card := by
    classical
    let row (a : ℕ × ℕ) := (layer (n/F a.2) 0).image (fun u => F a.2*u)
    have h : layer n 0 ⊆ terminal n ∪ (roughAtoms n).biUnion row := by
      intro t ht
      obtain ⟨htn,c,b,hw,_⟩ := mem_filter.mp ht
      by_cases small : ∀ p ∈ c.primeFactors, p^8 < n
      · exact mem_union_left _ (mem_filter.mpr ⟨htn,c,b,hw,small⟩)
      · push Not at small
        obtain ⟨p,hp,hle⟩ := small
        obtain ⟨ha,fv,dw,_⟩ := peel hn hw hp
        have hr : (p,p ^ c.factorization p) ∈ roughAtoms n := mem_filter.mpr ⟨ha,hle⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨_,hr,mem_image.mpr ⟨_,mem_layer_of_witness (shrink hn hr).1.ne' dw (Nat.zero_le _),fv⟩⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun a _ => Finset.card_image_le)) _))
  let scale (n : ℕ) : ℝ := 1 + Real.log n
  have scale_ge (n : ℕ) : 1 ≤ scale n := by dsimp [scale]; linarith [Real.log_natCast_nonneg n]
  have scale_small {m n : ℕ} (hm : 0 < m) (hs : m^2 ≤ n) (hl : 1 ≤ Real.log n) :
      scale m ≤ (3/4 : ℝ) * scale n := by
    have hh : (m:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hs
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have h := Real.log_le_log (pow_pos hm' 2) hh
    rw [Real.log_pow] at h
    unfold scale
    norm_num at h
    linarith
  have propagate {a : ℕ} (small : ∀ᶠ n : ℕ in atTop, ((terminal n).card:ℝ) ≤ (Real.log n)^a) :
      ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ((layer n 0).card:ℝ) ≤ (Real.log n)^d := by
    have logTop : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N,hN⟩ := eventually_atTop.mp (small.and ((logTop.eventually_ge_atTop 1).and (eventually_ge_atTop 3)))
    let C : ℝ := 2 + ∑ k ∈ range N, ((layer k 0).card : ℝ)
    let d := a + 24
    have cpos : 2 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (sum_nonneg (fun k _ => by positivity))
    have master (n : ℕ) : ((layer n 0).card : ℝ) ≤ C * (scale n)^d := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        have v := scale_ge n
        have v0 : 0 ≤ scale n := by linarith only [v]
        have C0 : 0 ≤ C := by linarith only [cpos]
        have vd : 1 ≤ scale n ^ d := one_le_pow₀ v
        by_cases hlarge : N ≤ n
        · obtain ⟨ht,hlog,hn⟩ := hN n hlarge
          have hn0 : n ≠ 0 := by omega
          have sumBound : (∑ i ∈ roughAtoms n, ((layer (n/F i.2) 0).card : ℝ)) ≤
              (roughAtoms n).card * (C * ((3/4:ℝ)^24 * (scale n)^d)) := by
            rw [← nsmul_eq_mul,← sum_const]
            apply sum_le_sum
            intro i hi
            obtain ⟨hm,hs⟩ := shrink hn0 hi
            have hlt : n/F i.2 < n := by by_contra! no; nlinarith only [hs,hn,no,Nat.mul_le_mul no no]
            have hb := pow_le_pow_left₀ (by linarith only [scale_ge (n/F i.2)] : 0 ≤ scale (n/F i.2))
              (scale_small hm hs hlog) d
            rw [mul_pow] at hb
            have hd : (3/4:ℝ)^d ≤ (3/4:ℝ)^24 := by
              apply pow_le_pow_of_le_one (by norm_num) (by norm_num); dsimp [d]; omega
            exact (ih _ hlt).trans (mul_le_mul_of_nonneg_left (hb.trans
              (mul_le_mul_of_nonneg_right hd (pow_nonneg v0 d))) C0)
          have hr : ((roughAtoms n).card : ℝ) ≤ 64 := by exact_mod_cast roughAtoms_card n hn0
          have tot := split_count hn0
          have totR : ((layer n 0).card : ℝ) ≤ (terminal n).card + ∑ i ∈ roughAtoms n, ((layer (n/F i.2) 0).card : ℝ) := by exact_mod_cast tot
          have htv : ((terminal n).card : ℝ) ≤ scale n ^ d := by
            apply ht.trans
            apply (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log n) (show Real.log n ≤ scale n by dsimp [scale]; linarith) a).trans
            apply pow_le_pow_right₀ v
            dsimp [d]; omega
          have hb := mul_le_mul_of_nonneg_right hr (mul_nonneg C0 (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) 24) (pow_nonneg v0 d)))
          have K : 64 * (3/4:ℝ)^24 ≤ 1/2 := by norm_num
          have hc : (64 * (3/4:ℝ)^24) * (C * (scale n)^d) ≤ 1/2*(C * (scale n)^d) :=
            mul_le_mul_of_nonneg_right K (mul_nonneg C0 (pow_nonneg v0 d))
          have hvC : 2 * (scale n)^d ≤ C * (scale n)^d := mul_le_mul_of_nonneg_right cpos (pow_nonneg v0 d)
          linarith only [totR,sumBound,hb,hc,htv,hvC]
        · have hs := Finset.single_le_sum (s:=range N) (f:=fun k => ((layer k 0).card:ℝ))
              (fun k _ => by positivity) (mem_range.mpr (by omega : n < N))
          have hc : ((layer n 0).card : ℝ) ≤ C := by unfold C; linarith
          exact hc.trans (le_mul_of_one_le_right (by linarith) vd)
    refine ⟨d+1,?_⟩
    filter_upwards [logTop.eventually_ge_atTop (max 1 (C*2^d))] with n hn
    have h1 := (le_max_left _ _).trans hn
    have hb := (le_max_right _ _).trans hn
    have hV : scale n ≤ 2*Real.log n := by dsimp [scale]; linarith
    have hpow := pow_le_pow_left₀ (by linarith [scale_ge n] : 0 ≤ scale n) hV d
    rw [mul_pow] at hpow
    calc
      _ ≤ _ := master n
      _ ≤ C * (2^d * Real.log n^d) := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ Real.log n^(d+1) := by
        rw [← mul_assoc,pow_succ (Real.log n) d,mul_comm (Real.log n^d) (Real.log n)]
        exact mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith) _)

  obtain ⟨a,ha⟩ := one
  obtain ⟨b,hb⟩ := two
  have logTop : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have terminalBound : ∀ᶠ n : ℕ in atTop, ((terminal n).card:ℝ) ≤ (Real.log n)^(a+b) := by
    filter_upwards [ha,hb,logTop.eventually_ge_atTop 1] with n small large hlog
    by_cases hs : ∀ p ∈ n.primeFactors, p^8 < n
    · have sub : terminal n ⊆ n.divisors.filter (fun t => ∃ c b, Witness n t c b) := by
        intro t ht
        obtain ⟨htn,c,b,w,_⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨htn,c,b,w⟩
      have hcard : ((terminal n).card:ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card sub)
      exact hcard.trans ((small hs).trans (pow_le_pow_right₀ hlog (by omega)))
    · push Not at hs
      exact (large hs).trans (pow_le_pow_right₀ hlog (by omega))
  obtain ⟨d,hd⟩ := propagate terminalBound
  refine ⟨d,?_⟩
  filter_upwards [hd] with n hn
  rw [zero_layer] at hn
  exact hn

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R2
