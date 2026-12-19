import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1

/-!
# Two moments for products of primes near a square

Credit: @ihor-sokoliuk

Put K = floor(sqrt n) and z = floor(2K/5)+1. Count the products of two
primes of size at least 17K/20 in each of five consecutive intervals of
length z beginning at K²-z. The first and second moments below force
every interval to contain a product. For each n one of these intervals
lies strictly below n at distance less than 2z. This gives a uniform
margin on the scale of K, hence the strict endpoint assertion.

The hypotheses use P = π(floor(3K/2)) - π(floor(K/2)) for normalization.
Both are open. The heuristic count per interval is approximately
(2/5) log(20/17) K / (log K)², or about 0.065 P² / K.
-/

open Filter Finset
open scoped Classical
namespace OMA.R_Erdos385_erdos_385_parts_ii_R1_H1_R1

/-- If one of the five counts vanishes, the other four cannot
simultaneously supply the required mass and avoid excess collisions. -/
theorem five_positive (A : ℕ → ℕ) {K P : ℕ}
    (hfirst : 5 * P^2 < 16 * K * ∑ j ∈ range 5, A j)
    (hsecond : 256 * K^2 * (∑ j ∈ range 5, (A j)^2) ≤ 6 * P^4)
    {j : ℕ} (hj : j < 5) : 0 < A j := by
  by_contra! h
  have hz : A j = 0 := by omega
  have hj' := mem_range.mpr hj
  have hS : (∑ i ∈ (range 5).erase j, A i) = ∑ i ∈ range 5, A i := by
    rw [← add_sum_erase _ A hj',hz,zero_add]
  have hC : (∑ i ∈ (range 5).erase j, (A i)^2) = ∑ i ∈ range 5, (A i)^2 := by
    rw [← add_sum_erase _ (fun i => (A i)^2) hj',hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hc := sum_mul_sq_le_sq_mul_sq ((range 5).erase j) (fun _ => (1 : ℕ)) A
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hj',
    card_range,hS,hC] at hc
  have hcontra : 25*P^4 < 24*P^4 := by
    calc
      _ = (5*P^2)^2 := by ring
      _ < (16*K * ∑ i ∈ range 5, A i)^2 :=
        Nat.pow_lt_pow_left hfirst (by decide : 2 ≠ 0)
      _ = 256*K^2*(∑ i ∈ range 5, A i)^2 := by ring
      _ ≤ 256*K^2*(4 * ∑ i ∈ range 5, (A i)^2) := Nat.mul_le_mul_left _ hc
      _ = 4*(256*K^2*(∑ i ∈ range 5, (A i)^2)) := by ring
      _ ≤ 4*(6*P^4) := Nat.mul_le_mul_left _ hsecond
      _ = _ := by ring
  omega

/-- The chosen interval lies strictly below n, including when n is
a square or exactly on a bin boundary. -/
theorem prior_interval (n : ℕ) :
    let K := n.sqrt
    let z := 2*K/5+1
    ∃ j < 5, ∀ m ∈ Ico (K^2+j*z-z) (K^2+j*z), m < n ∧ n < m + 2*z := by
  intro K z
  have hlow : K^2 ≤ n := Nat.sqrt_le' n
  have hhigh : n ≤ K^2 + 2*K := by
    simpa [pow_two,two_mul,add_assoc] using Nat.sqrt_le_add n
  let j := (n-K^2)/z
  have hz : 0 < z := by dsimp [z]; omega
  have hj : j < 5 := by
    apply (Nat.div_lt_iff_lt_mul hz).mpr
    dsimp [z]
    omega
  have hleft : j*z ≤ n-K^2 := Nat.div_mul_le_self _ _
  have hright : n-K^2 < (j+1)*z := by
    apply (Nat.div_lt_iff_lt_mul hz).mp
    exact Nat.lt_succ_self j
  rw [add_mul,one_mul] at hright
  refine ⟨j,hj,?_⟩
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Ico.mp hm
  omega

/-- An explicit quantitative implication, independent of the endpoint
factorization or sieve. -/
theorem strict_witness (n T : ℕ) (hsize : 20*T+40 ≤ n.sqrt) :
    let K := n.sqrt
    let z := 2*K/5+1
    let P := Nat.primeCounting (3*K/2) - Nat.primeCounting (K/2)
    let A := fun j : ℕ => ((Ico (K^2+j*z-z) (K^2+j*z)).filter fun m =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17*K ≤ 20*p ∧ 17*K ≤ 20*q ∧ m=p*q).card
    5 * P^2 < 16 * K * (∑ j ∈ range 5, A j) →
    256 * K^2 * (∑ j ∈ range 5, (A j)^2) ≤ 6 * P^4 →
    ∃ i : ℕ, T < i ∧ i+1 < n+T ∧ ¬ (n+T-i).Prime ∧
      ∀ r : ℕ, r.Prime → r ≤ i → ¬ r ∣ n+T-i := by
  intro K z P A hfirst hsecond
  obtain ⟨j,hj,hbin⟩ := prior_interval n
  obtain ⟨m,hm⟩ := card_pos.mp (five_positive A hfirst hsecond hj)
  obtain ⟨hmem,p,q,hp,hq,hpK,hqK,he⟩ := mem_filter.mp hm
  obtain ⟨hmn,hnm⟩ := hbin m hmem
  change n < m + 2*z at hnm
  change 20*T+40 ≤ K at hsize
  dsimp only [z] at hnm
  let i := n+T-m
  have hip : i < p := by dsimp [i]; omega
  have hiq : i < q := by dsimp [i]; omega
  have hm1 : 1 < m := by
    rw [he]
    exact hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hsub : n+T-i = p*q := by dsimp [i]; omega
  refine ⟨i,by dsimp [i]; omega,by dsimp [i]; omega,?_,?_⟩
  · rw [hsub]
    exact Nat.not_prime_mul hp.ne_one hq.ne_one
  intro r hr hri hd
  rw [hsub] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · exact (hri.trans_lt hip).ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  exact (hri.trans_lt hiq).ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)

/-- Lower bound on the total number of products across the five intervals. -/
def H1 : Prop :=
  ∀ᶠ K : ℕ in atTop,
    let z := 2*K/5+1
    let P := Nat.primeCounting (3*K/2) - Nat.primeCounting (K/2)
    let A := fun j : ℕ => ((Ico (K^2+j*z-z) (K^2+j*z)).filter fun m =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17*K ≤ 20*p ∧ 17*K ≤ 20*q ∧ m=p*q).card
    5 * P^2 < 16 * K * ∑ j ∈ range 5, A j

/-- Upper bound on the number of ordered pairs in a common interval,
including the diagonal. -/
def H2 : Prop :=
  ∀ᶠ K : ℕ in atTop,
    let z := 2*K/5+1
    let P := Nat.primeCounting (3*K/2) - Nat.primeCounting (K/2)
    let A := fun j : ℕ => ((Ico (K^2+j*z-z) (K^2+j*z)).filter fun m =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17*K ≤ 20*p ∧ 17*K ≤ 20*q ∧ m=p*q).card
    256 * K^2 * (∑ j ∈ range 5, (A j)^2) ≤ 6 * P^4

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_parts_ii_R1.H1 := by
  intro h1 h2 T
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp (h1.and h2)
  refine eventually_atTop.mpr ⟨(max K₀ (20*T+40))^2,?_⟩
  intro n hn _ p q _ _ _ _ _
  have h := Nat.le_sqrt'.mpr hn
  obtain ⟨hlo,hhi⟩ := max_le_iff.mp h
  exact strict_witness n T hhi (hK n.sqrt hlo).1 (hK n.sqrt hlo).2

end OMA.R_Erdos385_erdos_385_parts_ii_R1_H1_R1
