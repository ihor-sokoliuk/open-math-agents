import OMAReductions.R_OeisA401006_eventually_prime_R1

-- Credit: @ihor-sokoliuk
/-!
A bounded run of appended primes gives affine relations with small positive
constant terms. Hence any two entries in the run have small gcd. A large
integer with only small primes needs a large prime power. No prime can
supply such a power twice in the same short run.
-/

namespace OMA.R_OeisA401006_eventually_prime_R1_H1_R2

open OeisA401006 Filter

theorem affine_segment (u p : ℕ → ℕ) (hp : ∀ i, 0 < p i)
    (step : ∀ i, p i * u (i+1) = 10^decimalDigitCount (p i) * u i + (p i)^2)
    (B t k : ℕ) (cap : ∀ i < k, p (t+i) ≤ B) :
    ∃ b d c : ℕ, 0 < d ∧ d ≤ (10*B+B^2+1)^k ∧ c ≤ (10*B+B^2+1)^k ∧
      (0 < k → 0 < c) ∧ d * u (t+k) = b * u t + c := by
  induction k with
  | zero => exact ⟨1,1,0,by simp⟩
  | succ k ih =>
    obtain ⟨b,d,c,hd,hdb,hcb,_,he⟩ := ih fun i hi => cap i (by omega)
    have hl := cap k (by omega)
    have hp' := hp (t+k)
    let M := 10^decimalDigitCount (p (t+k))
    let C := 10*B+B^2+1
    have hM : M ≤ 10*B := by
      unfold M decimalDigitCount
      rw [if_neg hp'.ne']
      exact (Nat.base_pow_length_digits_le 10 _ (by decide) hp'.ne').trans
        (Nat.mul_le_mul_left _ hl)
    refine ⟨M*b,d*p (t+k),M*c+d*(p (t+k))^2,Nat.mul_pos hd hp',?_,?_,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul hdb (by omega)
    · calc
        _ ≤ 10*B*C^k + C^k*B^2 :=
          Nat.add_le_add (Nat.mul_le_mul hM hcb)
            (Nat.mul_le_mul hdb (Nat.pow_le_pow_left hl _))
        _ ≤ C^(k+1) := by rw [pow_succ C k]; unfold C; nlinarith
    · intro _
      exact Nat.add_pos_right _ (Nat.mul_pos hd (pow_pos hp' _))
    · rw [← Nat.add_assoc, mul_assoc,step]
      change d * (M*u (t+k)+(p (t+k))^2) = _
      rw [mul_add, mul_left_comm d M,he]
      ring

theorem gcd_bound (u p : ℕ → ℕ) (hp : ∀ i, 0 < p i)
    (step : ∀ i, p i * u (i+1) = 10^decimalDigitCount (p i) * u i + (p i)^2)
    (B t k : ℕ) (hk : 0 < k) (cap : ∀ i < k, p (t+i) ≤ B) :
    Nat.gcd (u t) (u (t+k)) ≤ (10*B+B^2+1)^k := by
  obtain ⟨b,d,c,_,_,hc,hpos,he⟩ := affine_segment u p hp step B t k cap
  have hd : Nat.gcd (u t) (u (t+k)) ∣ d * u (t+k) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  rw [he] at hd
  have hg := (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) b)).mp hd
  exact (Nat.le_of_dvd (hpos hk) hg).trans hc

private theorem big_power (n B L : ℕ) (hL : 0 < L) (hn : L^B.primeCounting < n)
    (hb : n.maxPrimeFac ≤ B) :
    ∃ q ∈ B.primesLE, ∃ e : ℕ, L < q^e ∧ q^e ∣ n := by
  have hn' : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ B.primesLE := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_maxPrimeFac hn' hp
      (Nat.dvd_of_mem_primeFactors hq)).trans hb,hp⟩
  by_contra! h
  apply (not_le_of_gt hn)
  calc
    n = ∏ q ∈ n.primeFactors, q^(n.factorization q) := Nat.prod_primeFactors_pow_factorization hn'
    _ ≤ ∏ _q ∈ n.primeFactors, L := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      apply le_of_not_gt
      intro he
      exact h q (hsub hq) _ he
        (((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn').mpr le_rfl)
    _ ≤ L^B.primeCounting := by
      rw [Finset.prod_const,← Nat.primesLE_card_eq_primeCounting]
      exact Nat.pow_le_pow_right hL (Finset.card_le_card hsub)

private theorem common_power (q L x y : ℕ) (hxp : 0 < x) (hx : ∃ e : ℕ, L < q^e ∧ q^e ∣ x)
    (hy : ∃ e : ℕ, L < q^e ∧ q^e ∣ y) : L < Nat.gcd x y := by
  obtain ⟨e,he,hd⟩ := hx
  obtain ⟨f,hf,hg⟩ := hy
  have hq : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hxp
  rcases le_total e f with h|h
  · exact he.trans_le (Nat.le_of_dvd hq (Nat.dvd_gcd hd ((pow_dvd_pow q h).trans hg)))
  · exact hf.trans_le (Nat.le_of_dvd hq (Nat.dvd_gcd ((pow_dvd_pow q h).trans hd) hg))

theorem window_escape (u : ℕ → ℕ) (hu : Monotone u) (h1 : ∀ i, 1 < u i)
    (step : ∀ i, (u i).maxPrimeFac * u (i+1) =
      10^decimalDigitCount (u i).maxPrimeFac * u i + (u i).maxPrimeFac^2)
    (B t : ℕ) (ht : (10*B+B^2+1)^(B.primeCounting^2) < u t) :
    ∃ i ≤ B.primeCounting, B < (u (t+i)).maxPrimeFac := by
  let N := B.primeCounting
  let L := (10*B+B^2+1)^N
  have hL : 0 < L := by unfold L; positivity
  have he : L^N < u t := by
    unfold L N
    rw [← pow_mul,← sq]
    exact ht
  by_contra! cap
  have ex (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      ∃ q ∈ B.primesLE, ∃ e : ℕ, L < q^e ∧ q^e ∣ u (t+i) := by
    rw [Finset.mem_range] at hi
    exact big_power _ B L hL (he.trans_le (hu (by omega))) (cap _ (by omega))
  choose! f hf hf' using ex
  have hc : B.primesLE.card < (Finset.range (N+1)).card := by
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨i,hi,j,hj,hne,heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := f) (fun i hi => hf i hi)
  have bad (i j : ℕ) (hi : i ∈ Finset.range (N+1)) (hj : j ∈ Finset.range (N+1))
      (lt : i < j) (eq : f i = f j) : False := by
    have hi' := hf' i hi
    have hj' := hf' j hj
    rw [eq] at hi'
    have large := common_power (f j) L _ _ (Nat.zero_lt_of_lt (h1 (t+i))) hi' hj'
    rw [Finset.mem_range] at hi hj
    have small := gcd_bound u (fun z => (u z).maxPrimeFac)
      (fun z => (Nat.prime_maxPrimeFac_of_one_lt _ (h1 z)).pos) step B (t+i) (j-i)
      (by omega) (by
        intro l hl
        rw [Nat.add_assoc]
        exact cap _ (by omega))
    rw [show t+i+(j-i) = t+j by omega] at small
    exact (not_le_of_gt large) (small.trans (Nat.pow_le_pow_right (by omega) (by omega : j-i ≤ N)))
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact bad i j hi hj lt heq
  · exact bad j i hj hi lt heq.symm

theorem orbit_growth (u : ℕ → ℕ) (h0 : 1 < u 0) (hne : ∀ i, ¬ (u i).Prime)
    (ha : ∀ i, u (i+1) = a (u i)) :
    (∀ i, 1 < u i) ∧ StrictMono u ∧
    (∀ i, u (i+1) = u i / (u i).maxPrimeFac * 10^decimalDigitCount (u i).maxPrimeFac
      + (u i).maxPrimeFac) ∧
    (∀ i, (u i).maxPrimeFac * u (i+1) =
      10^decimalDigitCount (u i).maxPrimeFac * u i + (u i).maxPrimeFac^2) := by
  have recu (i) (hi : 1 < u i) : u (i+1) = u i / (u i).maxPrimeFac *
      10^decimalDigitCount (u i).maxPrimeFac + (u i).maxPrimeFac := by
    rw [ha i, a, if_neg hi.not_ge, if_neg (hne i)]
    rfl
  have prod (i) : u i / (u i).maxPrimeFac * (u i).maxPrimeFac = u i :=
    Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have grow (i) (hi : 1 < u i) : u i < u (i+1) := by
    have hp := Nat.prime_maxPrimeFac_of_one_lt _ hi
    have hlt : (u i).maxPrimeFac < 10 ^ decimalDigitCount (u i).maxPrimeFac := by
      rw [decimalDigitCount,if_neg hp.ne_zero]
      exact Nat.lt_base_pow_length_digits (by decide)
    rw [recu i hi]
    exact lt_of_le_of_lt ((prod i).symm.le.trans (Nat.mul_le_mul_left _ hlt.le))
      (Nat.lt_add_of_pos_right hp.pos)
  have h1 (i) : 1 < u i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact ih.trans (grow i ih)
  refine ⟨h1,strictMono_nat_of_lt_succ fun i => grow i (h1 i),fun i => recu i (h1 i),?_⟩
  intro i
  rw [recu i (h1 i), mul_add, ← sq]
  congr 1
  rw [← mul_assoc, mul_comm (u i).maxPrimeFac, prod i, mul_comm]

/-- Along a composite orbit, every sufficiently late window of π(B)+1
successive terms contains a largest prime factor greater than B. -/
theorem orbit_windows (n : ℕ) (hn : 2 ≤ n) (hne : ∀ i : ℕ, ¬ ((a^[i]) n).Prime)
    (B : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ i ≤ B.primeCounting,
      B < ((a^[t+i]) n).maxPrimeFac := by
  let u := fun i : ℕ => (a^[i]) n
  obtain ⟨h1,mono,_,step⟩ := orbit_growth u hn hne (fun i => Function.iterate_succ_apply' a i n)
  filter_upwards [eventually_gt_atTop ((10*B+B^2+1)^(B.primeCounting^2))] with t ht
  exact window_escape u mono.monotone h1 step B t (ht.trans_le mono.le_apply)

theorem cofactor_coprime (m p z w : ℕ) (hp : p.Prime) (hm : 1 < m) (hlt : m < p)
    (h : z*w = m*10^decimalDigitCount p+p) : m.Coprime z := by
  have hd : m.gcd z ∣ z*w := dvd_mul_of_dvd_left (Nat.gcd_dvd_right m z) _
  rw [h] at hd
  have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m z) _)).mp hd
  have hle := Nat.le_of_dvd (show 0 < m by omega) (Nat.gcd_dvd_left m z)
  exact ((Nat.dvd_prime hp).mp hv).resolve_right (by omega)

theorem cofactor_escape (u m p : ℕ → ℕ) (mono : StrictMono u)
    (prod : ∀ i, u i = m i * p i)
    (bounds : ∀ c : ℕ, ∃ B : ℕ, ∀ i, m i = c → p i ≤ B) :
    Tendsto m atTop atTop := by
  apply tendsto_atTop.2
  intro A
  by_contra he
  have fr : ∃ᶠ i in atTop, m i < A := by simpa [frequently_atTop] using he
  have ff : ∃ᶠ i in atTop, ∃ c ∈ Finset.range A, m i = c :=
    fr.mono fun i hi => ⟨m i, Finset.mem_range.mpr hi,rfl⟩
  obtain ⟨c,_,hc⟩ := (frequently_exists_finset (Finset.range A)).mp ff
  obtain ⟨B,hB⟩ := bounds c
  obtain ⟨i,hi,heq⟩ := frequently_atTop'.mp hc (c*B)
  have h : i ≤ u i := mono.le_apply
  rw [prod i,heq] at h
  exact hi.not_ge (h.trans (Nat.mul_le_mul_left _ (hB i heq)))


/-- In a stream avoiding prime cofactors, bound the primes attached to
one fixed cofactor at transitions to a coprime cofactor. -/
def H1 : Prop :=
  ∀ m p : ℕ → ℕ,
    (∀ i, 1 < m i ∧ ¬ (m i).Prime ∧ (p i).Prime ∧ (m i).maxPrimeFac ≤ p i) →
    (∀ i, m (i+1)*p (i+1) = m i * 10^decimalDigitCount (p i) + p i) →
    ∀ c : ℕ, ∃ B : ℕ, ∀ i, m i = c → c.Coprime (m (i+1)) → p i ≤ B

/-- A stream with cofactors tending to infinity and quantitatively
frequent large appended primes must have a prime cofactor somewhere. -/
def H2 : Prop :=
  ∀ m p : ℕ → ℕ,
    (∀ i, 1 < m i ∧ (p i).Prime ∧ (m i).maxPrimeFac ≤ p i) →
    (∀ i, m (i+1)*p (i+1) = m i * 10^decimalDigitCount (p i) + p i) →
    Tendsto m atTop atTop →
    (∀ B t : ℕ, (10*B+B^2+1)^(B.primeCounting^2) < m t*p t →
      ∃ i ≤ B.primeCounting, B < p (t+i)) →
    ∃ i, (m i).Prime

theorem main : H1 → H2 → OMA.R_OeisA401006_eventually_prime_R1.H1 := by
  intro h1 h2 n hn
  by_contra bad
  let u := fun i : ℕ => (a^[i]) n
  let p := fun i => (u i).maxPrimeFac
  let m := fun i => u i / p i
  have np (i) : ¬ (u i).Prime := fun h => bad ⟨i,Or.inl h⟩
  obtain ⟨hu,mono,recu,step⟩ := orbit_growth u hn np (fun i => Function.iterate_succ_apply' a i n)
  have prod (i) : u i = m i * p i := (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
  have hp (i) : (p i).Prime := Nat.prime_maxPrimeFac_of_one_lt _ (hu i)
  have hm (i) : 1 < m i := by
    have he := prod i
    by_contra! h
    rcases (show m i = 0 ∨ m i = 1 by omega) with h0|h0
    · rw [h0,zero_mul] at he
      have := hu i
      omega
    · rw [h0,one_mul] at he
      apply np i
      rw [he]
      exact hp i
  have le (i) : (m i).maxPrimeFac ≤ p i :=
    Nat.le_maxPrimeFac (show u i ≠ 0 by have := hu i; omega)
      (Nat.prime_maxPrimeFac_of_one_lt _ (hm i))
      (Nat.maxPrimeFac_dvd.trans (show m i ∣ u i by rw [prod i]; exact dvd_mul_right _ _))
  have nm (i) : ¬ (m i).Prime := by
    intro h
    have hle := le i
    rw [h.maxPrimeFac_eq_self] at hle
    exact bad ⟨i,Or.inr ⟨m i,p i,h,hp i,hle,prod i⟩⟩
  have recm (i) : m (i+1)*p (i+1) = m i * 10^decimalDigitCount (p i) + p i :=
    (prod (i+1)).symm.trans (recu i)
  have escape : Tendsto m atTop atTop := by
    apply cofactor_escape u m p mono prod
    intro c
    obtain ⟨B,hB⟩ := h1 m p (fun i => ⟨hm i,nm i,hp i,le i⟩) recm c
    refine ⟨max B c,fun i he => ?_⟩
    rcases le_or_gt (p i) c with l|g
    · exact l.trans (le_max_right _ _)
    have hc := cofactor_coprime (m i) (p i) (m (i+1)) (p (i+1))
      (hp i) (hm i) (by omega) (recm i)
    rw [he] at hc
    exact (hB i he hc).trans (le_max_left _ _)
  obtain ⟨i,hit⟩ := h2 m p (fun i => ⟨hm i,hp i,le i⟩) recm escape
    (fun B t ht => window_escape u mono.monotone hu step B t (by rw [prod t]; exact ht))
  exact nm i hit

end OMA.R_OeisA401006_eventually_prime_R1_H1_R2
