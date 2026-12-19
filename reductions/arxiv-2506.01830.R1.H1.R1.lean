import OMAReductions.R_arxiv_2506_01830_R1

-- Credit: @ihor-sokoliuk
/-!
For odd n > 1 write v = v₂(σ(n)), ω = the number of distinct prime factors.
We prove 7v < ω + c whenever the odd part of σ(n) is at least n.
The correction c is at most 5 and vanishes away from 3, 5 and 7.
The strict bound also holds in aggregate over any nondecreasing orbit segment.
-/

namespace OMA.R_arxiv_2506_01830_R1_H1_R1

open ArithmeticFunction Finset

private theorem factor_bound (p e q : ℕ) (hp : p.Prime) (hq : q+1 ≤ p) :
    q * sigma 1 (p^e) < (q+1)*p^e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, mul_add]
    have h : (q+1)*p^e ≤ p^(e+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hq
    linarith

private theorem prime_estimate (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    ((if p=3 then 4 else 1)*(if p=5 then 5 else 1)*(if p=7 then 2 else 1)) *
      (sigma 1 (p^e))^7 <
    ((if p=3 then 35 else 1)*(if p=5 then 12 else 1)*(if p=7 then 3 else 1)) *
      (2*(p^e)^7) := by
  have h (q : ℕ) (hq : q+1 ≤ p) := Nat.pow_lt_pow_left
    (factor_bound p e q hp hq) (by decide : 7 ≠ 0)
  by_cases h3 : p = 3
  · specialize h 2 (by omega)
    norm_num [mul_pow,h3] at h ⊢
    omega
  by_cases h5 : p = 5
  · specialize h 4 (by omega)
    norm_num [mul_pow,h5] at h ⊢
    omega
  by_cases h7 : p = 7
  · specialize h 6 (by omega)
    norm_num [mul_pow,h7] at h ⊢
    omega
  have hl : 11 ≤ p := by
    by_contra! hlt
    interval_cases p <;> contradiction
  specialize h 10 hl
  norm_num [mul_pow,h3,h5,h7] at h ⊢
  omega

theorem sigma_bound (n : ℕ) (ho : Odd n) (hn : 1 < n) :
    (sigma 1 n)^7 < 2 ^ (n.primeFactors.card +
      if 3 ∣ n then (if 5 ∣ n then 5 else 4)
      else if 5 ∣ n then 2 else if 7 ∣ n then 1 else 0) * n^7 := by
  have nz : n ≠ 0 := by omega
  let s := n.primeFactors
  let A (p : ℕ) := (if p=3 then 35 else 1)*(if p=5 then 12 else 1)*(if p=7 then 3 else 1)
  let B (p : ℕ) := (if p=3 then 4 else 1)*(if p=5 then 5 else 1)*(if p=7 then 2 else 1)
  let c : ℕ := if 3 ∣ n then (if 5 ∣ n then 5 else 4)
    else if 5 ∣ n then 2 else if 7 ∣ n then 1 else 0
  have hAB : (∏ p ∈ s, A p) ≤ (∏ p ∈ s, B p) * 2^c := by
    simp only [A,B,prod_mul_distrib,prod_ite_eq',s,Nat.mem_primeFactors,nz,
      ne_eq,not_false_eq_true,and_true,c]
    norm_num
    split_ifs <;> norm_num
  have hσ : (∏ p ∈ s, sigma 1 (p^(n.factorization p))) = sigma 1 n := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ nz]
    rfl
  have hprod : (∏ p ∈ s, B p * (sigma 1 (p^(n.factorization p)))^7) <
      ∏ p ∈ s, A p * (2*(p^(n.factorization p))^7) := by
    apply prod_lt_prod_of_nonempty _ _ (Nat.nonempty_primeFactors.mpr hn)
    · intro p h
      have hpos : 0 < B p := by unfold B; split_ifs <;> decide
      have hp := (Nat.prime_of_mem_primeFactors h).pos
      exact Nat.mul_pos hpos (pow_pos (sigma_pos_iff.mpr (pow_pos hp _)) _)
    · intro p h
      apply prime_estimate _ _ (Nat.prime_of_mem_primeFactors h)
      intro he
      have hd := Nat.dvd_of_mem_primeFactors h
      rw [he] at hd
      rw [Nat.odd_iff] at ho
      omega
  conv_lhs at hprod => rw [prod_mul_distrib,prod_pow,hσ]
  conv_rhs at hprod =>
    rw [prod_mul_distrib]
    arg 2
    rw [prod_mul_distrib,prod_const,prod_pow,← Nat.prod_primeFactors_pow_factorization nz]
  apply Nat.lt_of_mul_lt_mul_left
  calc
    (∏ p ∈ s, B p)*(sigma 1 n)^7 < _ := hprod
    _ ≤ ((∏ p ∈ s, B p)*2^c)*(2^s.card*n^7) := Nat.mul_le_mul_right _ hAB
    _ = (∏ p ∈ s, B p)*(2^(s.card+c)*n^7) := by rw [pow_add]; ring

private theorem step_bound (x y : ℕ) (ho : Odd x) (hp : 1 < x)
    (he : y = ordCompl[2] (sigma 1 x)) :
    2^(7*(sigma 1 x).factorization 2)*y^7 <
      2^(x.primeFactors.card + if 3 ∣ x then (if 5 ∣ x then 5 else 4)
        else if 5 ∣ x then 2 else if 7 ∣ x then 1 else 0) * x^7 := by
  have e : 2^((sigma 1 x).factorization 2) * y = sigma 1 x := by
    rw [he]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [mul_comm 7,pow_mul,←mul_pow,e]
  exact sigma_bound _ ho hp

theorem many_primes (n : ℕ) (ho : Odd n) (hn : 1 < n)
    (hle : n ≤ ordCompl[2] (sigma 1 n)) :
    7 * (sigma 1 n).factorization 2 ≤ n.primeFactors.card + 4 := by
  have h := step_bound n _ ho hn rfl
  have hc : 7*(sigma 1 n).factorization 2 <
      n.primeFactors.card + if 3 ∣ n then (if 5 ∣ n then 5 else 4)
        else if 5 ∣ n then 2 else if 7 ∣ n then 1 else 0 := by
    by_contra! h'
    exact (not_le_of_gt h) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h')
      (Nat.pow_le_pow_left hle _))
  split_ifs at hc <;> omega

theorem segment (u : ℕ → ℕ) (ho : ∀ j, Odd (u j)) (hp : ∀ j, 1 < u j)
    (step : ∀ j, u (j+1) = ordCompl[2] (sigma 1 (u j)))
    (k : ℕ) (hk : 0 < k) (hle : u 0 ≤ u k) :
    7 * (∑ j ∈ range k, (sigma 1 (u j)).factorization 2) <
    ∑ j ∈ range k, ((u j).primeFactors.card + if 3 ∣ u j then (if 5 ∣ u j then 5 else 4)
      else if 5 ∣ u j then 2 else if 7 ∣ u j then 1 else 0) := by
  let a (j : ℕ) := 7 * (sigma 1 (u j)).factorization 2
  let b (j : ℕ) := (u j).primeFactors.card + if 3 ∣ u j then (if 5 ∣ u j then 5 else 4)
    else if 5 ∣ u j then 2 else if 7 ∣ u j then 1 else 0
  have bound (i : ℕ) :
      2^(∑ j ∈ range (i+1), a j)*(u (i+1))^7 <
        2^(∑ j ∈ range (i+1), b j)*(u 0)^7 := by
    induction i with
    | zero => simpa [a,b] using step_bound (u 0) (u 1) (ho 0) (hp 0) (step 0)
    | succ i ih =>
      have e : 2^(a (i+1))*(u (i+2))^7 < 2^(b (i+1))*(u (i+1))^7 :=
        step_bound _ _ (ho _) (hp _) (step _)
      rw [sum_range_succ, sum_range_succ b, pow_add,pow_add]
      calc
        _ = 2^(∑ j ∈ range (i+1), a j)*(2^(a (i+1))*(u (i+2))^7) := by ring
        _ < 2^(∑ j ∈ range (i+1), a j)*(2^(b (i+1))*(u (i+1))^7) :=
          (Nat.mul_lt_mul_of_pos_left e (by positivity))
        _ = 2^(b (i+1))*(2^(∑ j ∈ range (i+1), a j)*(u (i+1))^7) := by ring
        _ < 2^(b (i+1))*(2^(∑ j ∈ range (i+1), b j)*(u 0)^7) :=
          Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = _ := by ring
  obtain _|i := k
  · omega
  rw [mul_sum]
  by_contra! h
  exact (not_le_of_gt (bound i)) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left hle _))

theorem high_valuation (m : ℕ) (ho : Odd m) (hp : 1 < m)
    (h : m ≤ ordCompl[2] (sigma 1 m)) (hd : 4 ∣ sigma 1 m) : 10 ≤ m.primeFactors.card := by
  have hv : 2 ≤ (sigma 1 m).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (sigma_pos 1 m (by omega)).ne').mp hd
  have := many_primes m ho hp h
  omega

/-- In the recurrent case only square returns with the strict valuation bound
on every return segment from the start need to be considered. -/
def H1 : Prop := ∀ m : ℕ, Odd m → IsSquare m → 1 < m →
    let u := fun j : ℕ => (fun x : ℕ => ordCompl[2] (sigma 1 x))^[j] m
    (∀ i : ℕ, ∃ j ≥ i, IsSquare (u j)) →
    (∀ k : ℕ, 0 < k → IsSquare (u k) →
      7 * (∑ j ∈ range k, (sigma 1 (u j)).factorization 2) <
        ∑ j ∈ range k, ((u j).primeFactors.card + if 3 ∣ u j then (if 5 ∣ u j then 5 else 4)
          else if 5 ∣ u j then 2 else if 7 ∣ u j then 1 else 0)) →
    ∃ k : ℕ, IsSquare (u k) ∧ u k < m

/-- Every tail from a square whose prefixes all obey the valuation bound
must contain a square. It suffices to consider a tail beginning at a minimum. -/
def H2 : Prop := ∀ m : ℕ, Odd m → IsSquare m → ∀ r : ℕ,
    let u := fun j : ℕ => (fun x : ℕ => ordCompl[2] (sigma 1 x))^[j+r] m
    (∀ k : ℕ, 0 < k →
      7 * (∑ j ∈ range k, (sigma 1 (u j)).factorization 2) <
        ∑ j ∈ range k, ((u j).primeFactors.card + if 3 ∣ u j then (if 5 ∣ u j then 5 else 4)
          else if 5 ∣ u j then 2 else if 7 ∣ u j then 1 else 0)) →
    ∃ k : ℕ, IsSquare (u k)

private theorem minimum_on (v : ℕ → ℕ) (P : ℕ → Prop) (h : ∃ i, P i) :
    ∃ r, P r ∧ ∀ i, P i → v r ≤ v i := by
  classical
  have hex : ∃ y, ∃ i, P i ∧ v i = y := by
    obtain ⟨i,hi⟩ := h
    exact ⟨v i,i,hi,rfl⟩
  obtain ⟨r,hr,he⟩ := Nat.find_spec hex
  exact ⟨r,hr,fun i hi => he ▸ Nat.find_min' hex ⟨i,hi,rfl⟩⟩

theorem main : H1 → H2 → OMA.R_arxiv_2506_01830_R1.H1 := by
  intro h1 h2 m ho hs
  let f (x : ℕ) := ordCompl[2] (sigma 1 x)
  let v (j : ℕ) := f^[j] m
  change ∃ j, v j = 1
  by_contra bad
  have odd (j : ℕ) : Odd (v j) := Nat.odd_iff.mpr
    (OMA.R_arxiv_2506_01830_R1.iter_odd m (Nat.odd_iff.mp ho) j)
  have pos (j : ℕ) : 1 < v j := by
    have := Nat.odd_iff.mp (odd j)
    have ne : v j ≠ 1 := fun h => bad ⟨j,h⟩
    omega
  have step (r j : ℕ) : v (j+1+r) = ordCompl[2] (sigma 1 (v (j+r))) := by
    rw [show j+1+r=j+r+1 by omega]
    exact Function.iterate_succ_apply' f (j+r) m
  have cofinal (i : ℕ) : ∃ j ≥ i, IsSquare (v j) := by
    obtain ⟨r,hr,hmin⟩ := minimum_on v (fun j => i ≤ j) ⟨i,le_rfl⟩
    have sq := h2 m ho hs r
    dsimp only at sq
    obtain ⟨k,hk⟩ := sq (fun k hk => segment (fun j => v (j+r))
      (fun j => odd _) (fun j => pos _) (step r) k hk (by
        rw [zero_add]
        exact hmin _ (by omega)))
    exact ⟨k+r,by omega,hk⟩
  obtain ⟨r,hr,hmin⟩ := minimum_on v (fun j => IsSquare (v j)) ⟨0,hs⟩
  have he (k : ℕ) : f^[k] (v r) = v (k+r) := (Function.iterate_add_apply f k r m).symm
  have descent := h1 (v r) (odd r) hr (pos r)
  change (∀ i, ∃ j ≥ i, IsSquare (f^[j] (v r))) → _ at descent
  have recurs (i : ℕ) : ∃ j ≥ i, IsSquare (f^[j] (v r)) := by
    obtain ⟨j,hj,hsj⟩ := cofinal (i+r)
    exact ⟨j-r,by omega,by rw [he,Nat.sub_add_cancel (by omega : r ≤ j)]; exact hsj⟩
  specialize descent recurs
  obtain ⟨k,hk,hlt⟩ := descent (fun k hk hsq => segment (fun j => f^[j] (v r))
    (fun j => by rw [he]; exact odd _) (fun j => by rw [he]; exact pos _)
    (fun j => Function.iterate_succ_apply' f j (v r)) k hk (by
      change IsSquare (f^[k] (v r)) at hsq
      rw [he] at hsq
      change v r ≤ f^[k] (v r)
      rw [he]
      exact hmin _ hsq))
  change IsSquare (f^[k] (v r)) at hk
  change f^[k] (v r) < v r at hlt
  rw [he] at hk hlt
  exact (not_lt_of_ge (hmin _ hk)) hlt

end OMA.R_arxiv_2506_01830_R1_H1_R1
