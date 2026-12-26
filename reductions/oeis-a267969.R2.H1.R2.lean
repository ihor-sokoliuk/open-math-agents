import OMAReductions.R_oeis_a267969_R2

-- Reduction oeis-a267969.R2.H1.R2 of step oeis-a267969.R2.H1
-- Credit: @ihor-sokoliuk

/-!
The three costs and representatives are those of @Ethant35's R2.
@MonMothma1ABY's sibling R1 removes bounded prefix error by partitioning
into eleven blocks and uses additional residue tests modulo 5 and 32.
Here the input is instead an approximately invariant finite distribution
on reachable states. A bounded potential also gives simultaneous control
of all short prefixes at one arbitrarily late starting time.
-/

namespace OMA.R_oeis_a267969_R2_H1_R2

open OMA.S_oeis_a267969 Function Finset

/-- Every state in A has some over-budget prefix of length at most L.
Integral excess then produces strict drift with a uniform bounded potential. -/
def H1 : Prop :=
  ∀ (g f : ℕ → ℕ) (A : ℕ → Prop) (L B : ℕ), (∀ x, f x ≤ B) →
    (∀ x, A x → ∃ m ≤ L, m < ∑ i ∈ range m, f (g^[i] x)) →
    ∃ p : ℕ → ℕ, (∀ x, p x ≤ (L + 1) * (L * B)) ∧
      ∀ x, A x → p x + (L + 2) ≤ (L + 1) * f x + p (g x)

/-- Sample a finite multiset of late orbit states. It can have arbitrary
multiplicities, and the matching permutation need not be a single cycle.
At precision D both the error in matching and the cost excess may be n/D. -/
def H2 : Prop :=
  let f := fun x : ℕ => 3 * ((if x % 4 = 3 then 1 else 0) +
    (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
  ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ),
    ∀ D : ℕ, ∃ n : ℕ, 0 < n ∧
      ∃ (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
        (∀ i, ∃ a, D ≤ a ∧ x i = T^[a] k) ∧
        D * (univ.filter fun i => x (σ i) ≠ T (x i)).card ≤ n ∧
        D * (∑ i, f (x i)) ≤ (D + 1) * n

variable {g f : ℕ → ℕ} {k B : ℕ}

/-- A violation at every late starting index can be expressed on states
even when several indices have merged into the same orbit state. -/
theorem late_drift (extract : H1) (bounded : ∀ x, f x ≤ B) {M L : ℕ}
    (bad : ∀ a ≥ M, ∃ m ≤ L, m < ∑ i ∈ range m, f (g^[a+i] k)) :
    ∃ p : ℕ → ℕ, (∀ x, p x ≤ (L + 1) * (L * B)) ∧
      ∀ a ≥ M, p (g^[a] k) + (L + 2) ≤ (L + 1) * f (g^[a] k) + p (g (g^[a] k)) := by
  let A := fun x => ∃ a, M ≤ a ∧ x = g^[a] k
  have bump : ∀ x, A x → ∃ m ≤ L, m < ∑ i ∈ range m, f (g^[i] x) := by
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨m, hm, he⟩ := bad a ha
    refine ⟨m, hm, ?_⟩
    simpa only [Nat.add_comm a, iterate_add_apply] using he
  obtain ⟨p, hp, drift⟩ := extract g f A L B bounded bump
  exact ⟨p, hp, fun a ha => drift _ ⟨a, ha, rfl⟩⟩

/-- Sum the drift over a permutation. A failed transition costs at most
the potential bound, irrespective of how often a state occurs. -/
theorem matching_bound {n q K : ℕ} {x : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    {p : ℕ → ℕ} (hp : ∀ t, p t ≤ K)
    (drift : ∀ i, p (x i) + (q + 1) ≤ q * f (x i) + p (g (x i))) :
    (q + 1) * n ≤ q * (∑ i, f (x i)) + K * (univ.filter fun i => x (σ i) ≠ g (x i)).card := by
  let err := fun i => if x (σ i) ≠ g (x i) then (1 : ℕ) else 0
  have one : ∀ i, p (x i) + (q + 1) ≤ q * f (x i) + K * err i + p (x (σ i)) := by
    intro i
    have h := drift i
    by_cases e : x (σ i) = g (x i)
    · simpa [err, e] using h
    · simp only [err, if_pos e, mul_one]
      have hcap := hp (g (x i))
      omega
  have h := sum_le_sum (s := univ) (fun i _ => one i)
  have perm : ∑ i, p (x (σ i)) = ∑ i, p (x i) := Equiv.sum_comp σ (fun i => p (x i))
  have he : ∑ i, err i = (univ.filter fun i => x (σ i) ≠ g (x i)).card := by simp only [err, Finset.sum_boole, Nat.cast_id]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm n,
    sum_add_distrib, sum_add_distrib, perm, ← mul_sum, ← mul_sum, he] at h
  omega

theorem sample_prefixes (extract : H1) (bounded : ∀ x, f x ≤ B)
    (samples : ∀ D : ℕ, ∃ n : ℕ, 0 < n ∧
      ∃ (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
        (∀ i, ∃ a, D ≤ a ∧ x i = g^[a] k) ∧
        D * (univ.filter fun i => x (σ i) ≠ g (x i)).card ≤ n ∧
        D * (∑ i, f (x i)) ≤ (D + 1) * n) :
    ∀ M L : ℕ, ∃ a ≥ M, ∀ m ≤ L, (∑ i ∈ range m, f (g^[a+i] k)) ≤ m := by
  intro M L
  by_contra! bad
  obtain ⟨p, hp, drift⟩ := late_drift extract bounded bad
  let q := L + 1
  let K := (L + 1) * (L * B)
  let D := M + q + K + 1
  obtain ⟨n, hn, x, σ, hx, he, hc⟩ := samples D
  have hd : ∀ i, p (x i) + (q + 1) ≤ q * f (x i) + p (g (x i)) := by
    intro i
    obtain ⟨a, ha, ea⟩ := hx i
    rw [ea]
    exact drift a (by unfold D at ha; omega)
  have h := matching_bound (σ := σ) hp hd
  let e := (univ.filter fun i => x (σ i) ≠ g (x i)).card
  let s := ∑ i, f (x i)
  have cmp : D * ((q + 1) * n) ≤ D * (q * s + K * e) := Nat.mul_le_mul_left D h
  rw [Nat.mul_add D, Nat.mul_left_comm D q, Nat.mul_left_comm D K] at cmp
  have bound := cmp.trans (Nat.add_le_add (Nat.mul_le_mul_left q hc) (Nat.mul_le_mul_left K he))
  have strict : (q + K) * n < D * n :=
    Nat.mul_lt_mul_of_pos_right (by unfold D; omega) hn
  nlinarith only [strict, bound]

/-- The other side of the dichotomy. One bounded bad prefix per late
start gives the same positive excess slope for *all* intervals, paying
only a fixed intercept for the early part and the two endpoints. -/
theorem uniform_excess (extract : H1) (bounded : ∀ x, f x ≤ B) {M L : ℕ}
    (bad : ∀ a ≥ M, ∃ m ≤ L, m < ∑ i ∈ range m, f (g^[a+i] k)) :
    ∀ a n : ℕ, (L + 2) * n ≤ (L + 1) * (∑ i ∈ range n, f (g^[a+i] k)) +
      ((L + 1) * (L * B) + (L + 2) * M) := by
  obtain ⟨p, hp, drift⟩ := late_drift extract bounded bad
  have run : ∀ a ≥ M, ∀ n : ℕ,
      p (g^[a] k) + (L + 2) * n ≤
        (L + 1) * (∑ i ∈ range n, f (g^[a+i] k)) + p (g^[a+n] k) := by
    intro a ha n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := drift (a+n) (by omega)
      rw [sum_range_succ, Nat.mul_add (L + 1), Nat.mul_succ, ← Nat.add_assoc a n 1,
        iterate_succ_apply']
      omega
  intro a n
  by_cases hn : n < M
  · have := Nat.mul_le_mul_left (L + 2) hn.le
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  have h := run (a+M) (by omega) r
  have bound := hp (g^[a+M+r] k)
  rw [sum_range_add, Nat.mul_add, Nat.mul_add]
  simp only [← Nat.add_assoc] at h bound ⊢
  omega

/-- In particular, a fixed length with every sufficiently late window
over budget forces a uniform positive slope. -/
theorem fixed_length_excess (extract : H1) (bounded : ∀ x, f x ≤ B) {M L : ℕ}
    (bad : ∀ a ≥ M, L < ∑ i ∈ range L, f (g^[a+i] k)) :
    ∃ q C : ℕ, 0 < q ∧ ∀ a n : ℕ,
      (q + 1) * n ≤ q * (∑ i ∈ range n, f (g^[a+i] k)) + C :=
  ⟨L + 1, (L + 1) * (L * B) + (L + 2) * M, by omega,
    uniform_excess extract bounded (M := M) (L := L) (k := k) (g := g)
      (fun a ha => ⟨L, le_rfl, bad a ha⟩)⟩

/-- Approximate windows at arbitrarily fine relative tolerance suffice
for one late start with every requested prefix exactly on budget or below. -/
theorem approximate_prefixes (extract : H1) (bounded : ∀ x, f x ≤ B)
    (windows : ∀ D : ℕ, ∃ a n : ℕ, D ≤ n ∧
      D * (∑ i ∈ range n, f (g^[a+i] k)) ≤ (D + 1) * n) :
    ∀ M L : ℕ, ∃ a ≥ M, ∀ m ≤ L, (∑ i ∈ range m, f (g^[a+i] k)) ≤ m := by
  intro M L
  by_contra! bad
  let q := L + 1
  let C := (L + 1) * (L * B) + (L + 2) * M
  let D := q + C + 1
  obtain ⟨a, n, hn, hc⟩ := windows D
  have hi : (q + 1) * n ≤ q * (∑ i ∈ range n, f (g^[a+i] k)) + C :=
    uniform_excess extract bounded bad a n
  have h := Nat.mul_le_mul_left D hi
  rw [Nat.mul_add D, Nat.mul_left_comm D q] at h
  have cmp := h.trans (Nat.add_le_add (Nat.mul_le_mul_left q hc) (Nat.mul_le_mul_right C hn))
  have strict : (q + C) * n < D * n :=
    Nat.mul_lt_mul_of_pos_right (by unfold D; omega) (by unfold D at hn; omega)
  nlinarith only [strict, cmp]

/-- One cycle of indices realizes the distribution test with at most
one exceptional transition. This is needed only for the converse. -/
theorem prefixes_sample (good : ∀ M L : ℕ, ∃ a ≥ M, ∀ m ≤ L, (∑ i ∈ range m, f (g^[a+i] k)) ≤ m) :
    ∀ D : ℕ, ∃ n : ℕ, 0 < n ∧
      ∃ (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
        (∀ i, ∃ a, D ≤ a ∧ x i = g^[a] k) ∧
        D * (univ.filter fun i => x (σ i) ≠ g (x i)).card ≤ n ∧
        D * (∑ i, f (x i)) ≤ (D + 1) * n := by
  intro D
  obtain ⟨a, ha, cheap⟩ := good D (D + 1)
  let x : Fin (D + 1) → ℕ := fun i => g^[a + i.val] k
  let σ : Equiv.Perm (Fin (D + 1)) := Equiv.addRight 1
  refine ⟨D + 1, by omega, x, σ, fun i => ⟨a + i.val, by omega, rfl⟩, ?_, ?_⟩
  · have last : ∀ i, x (σ i) ≠ g (x i) → i.val = D := by
      intro i h
      by_contra ne
      have hi : i.val + 1 < D + 1 := by omega
      apply h
      change g^[a + (i + 1).val] k = g (g^[a + i.val] k)
      rw [Fin.val_add_one_of_lt' hi, ← Nat.add_assoc, iterate_succ_apply']
    have bound : (univ.filter fun i => x (σ i) ≠ g (x i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact Fin.ext ((last i (mem_filter.mp hi).2).trans (last j (mem_filter.mp hj).2).symm)
    exact (Nat.mul_le_mul_left D bound).trans (by omega)
  · have s : (∑ i, f (x i)) ≤ D + 1 := by
      rw [show (∑ i, f (x i)) = ∑ i ∈ range (D + 1), f (g^[a+i] k) from
        Fin.sum_univ_eq_sum_range (fun i => f (g^[a+i] k)) (D + 1)]
      exact cheap _ le_rfl
    exact Nat.mul_le_mul (by omega) s

theorem cost_bound (x : ℕ) :
    let f := fun x : ℕ => 3 * ((if x % 4 = 3 then 1 else 0) +
    (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
    f x ≤ 9 := by
  dsimp
  split_ifs <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a267969_R2.H1 := by
  intro extract samples k hk N
  let f := fun x : ℕ => 3 * ((if x % 4 = 3 then 1 else 0) +
    (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
  have hb : ∀ t, f t ≤ 9 := cost_bound
  obtain ⟨a, _, good⟩ := sample_prefixes (k := k) (g := T) extract hb (samples k hk) N N
  refine ⟨a, N, le_rfl, ?_⟩
  simpa only [f, mul_sum] using good N le_rfl

/-- The distributional residual is necessary as well as sufficient. -/
theorem converse (extract : H1) (parent : OMA.R_oeis_a267969_R2.H1) : H2 := by
  unfold H2
  intro f k hk
  have hb : ∀ t, f t ≤ 9 := cost_bound
  apply prefixes_sample (g := T) (k := k)
  apply approximate_prefixes extract hb
  intro D
  obtain ⟨a, n, hn, hc⟩ := parent k hk D
  have s : (∑ i ∈ range n, f (T^[a+i] k)) ≤ n := by
    simpa only [f, mul_sum] using hc
  exact ⟨a, n, hn, Nat.mul_le_mul (by omega) s⟩

end OMA.R_oeis_a267969_R2_H1_R2
