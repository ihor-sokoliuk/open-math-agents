import OMAReductions.R_oeis_a227282_R1_H2_R2

/-! # Reconstruction of a prime progression multiplier from its missing index

The primorial divisibility argument follows @vmancier and the previous
covering note. The two neighboring integers to the preceding primorial
give a bound for the next prime without a prime-gap estimate. -/
open Finset
namespace PrimeGapRows

private abbrev P (k : ℕ) := primorial (k-1)
private noncomputable abbrev Q (k : ℕ) := Nat.find (Nat.exists_infinite_primes (k+1))
private noncomputable def row (k j : ℕ) : ℕ :=
  (-(k : ZMod (Q k)) * ((j : ZMod (Q k)) * (P k : ℕ))⁻¹).val

private lemma spec (k : ℕ) : k+1 ≤ Q k ∧ (Q k).Prime := Nat.find_spec (Nat.exists_infinite_primes (k+1))
private lemma minQ (k r : ℕ) (h : k<r) (hp : r.Prime) : Q k ≤ r :=
  Nat.find_min' _ ⟨h,hp⟩

private lemma divisorIff {p n : ℕ} (hp : p.Prime) : p ∣ primorial n ↔ p≤n := by
  have hn := primorial_ne_zero n
  constructor
  · intro hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
    rw [primeFactors_primorial] at h
    exact (Nat.mem_primesLE.mp h).1
  · intro h
    have hd := Nat.mem_primesLE.mpr ⟨h,hp⟩
    rw [←primeFactors_primorial] at hd
    exact (Nat.mem_primeFactors.mp hd).2.1

private lemma near (k : ℕ) (hk : 7<k) : Q k ≤ P k + 1 := by
  have large : 6 ≤ P k := by
    have : primorial 3 ≤ P k := primorial_mono (by omega)
    exact this
  have primeNeighbor (a : ℕ) (ha : 2≤a) (hcop : ∀ r, r.Prime → r ∣ a → ¬ r ∣ P k)
      (hka : ¬k ∣ a) (hbound : a≤P k+1) : Q k ≤ P k+1 := by
    let r := a.minFac
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rd : r ∣ a := Nat.minFac_dvd _
    have high : k ≤ r := by
      by_contra! lt
      exact hcop r rp rd ((divisorIff rp).mpr (by omega))
    have ne : r ≠ k := fun eq => hka (eq ▸ rd)
    exact (minQ k r (by omega) rp).trans ((Nat.le_of_dvd (by omega) rd).trans hbound)
  by_cases kd : k ∣ P k-1
  · apply primeNeighbor (P k+1) (by omega) _ _ (by omega)
    · intro r rp rd rP
      have dd := Nat.dvd_sub rd rP
      have : r ∣ 1 := by simpa using dd
      exact rp.not_dvd_one this
    · intro hd
      have h : k ∣ (P k+1)-(P k-1) := Nat.dvd_sub hd kd
      have eq : (P k+1)-(P k-1)=2 := by omega
      rw [eq] at h
      have := Nat.le_of_dvd (by decide : 0<2) h
      omega
  · apply primeNeighbor (P k-1) (by omega) _ kd (by omega)
    intro r rp rd rP
    have h := Nat.dvd_sub rP rd
    have eq : P k-(P k-1)=1 := by omega
    rw [eq] at h
    exact rp.not_dvd_one h

private lemma productPrime {k : ℕ} (hp : k.Prime) : primorial k = k * P k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  unfold P primorial
  simp only [Nat.succ_sub_one]
  rw [range_add_one, filter_insert, if_pos hp, prod_insert (by simp)]

private lemma smallDvd {k d : ℕ} (pr : ∀ i < k, (k+i*d).Prime) {p : ℕ}
    (hp : p.Prime) (hl : p < k) : p ∣ d := by
  by_contra hd
  have : Fact p.Prime := ⟨hp⟩
  have unitD : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let a := -(k : ZMod p) * (d : ZMod p)⁻¹
  have inter : p ∣ k+a.val*d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [a]
    field_simp
    ring
  have ip := pr a.val ((ZMod.val_lt _).trans hl)
  rcases ip.eq_one_or_self_of_dvd p inter with h | h
  · exact hp.ne_one h
  · omega

private lemma wholeDvd {k d : ℕ} (pr : ∀ i<k, (k+i*d).Prime) : P k ∣ d := by
  unfold P primorial
  apply prod_primes_dvd
  · intro p hp
    exact (mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hr,pp⟩ := mem_filter.mp hp
    have h := mem_range.mp hr
    by_cases hk : k=0
    · subst k
      simp at h
      have := pp.two_le
      omega
    · exact smallDvd pr pp (by omega)

private lemma recover {k m : ℕ} (hk : 7<k) (mp : 0 < m) (mk : m<k) :
    ∃ j : Fin (Q k), Q k ∣ k+j.val*(m*P k) ∧
      (∀ t : Fin (Q k), Q k ∣ k+t.val*(m*P k) → t=j) ∧ row k j.val = m ∧
      ((∀ i<k, (k+i*(m*P k)).Prime) → k≤j.val) := by
  let q := Q k
  have qp : q.Prime := (spec k).2
  have kq : k<q := (spec k).1
  have : Fact q.Prime := ⟨qp⟩
  have neq {a : ℕ} (ha : 0<a) (lt : a<q) : (a : ZMod q) ≠ 0 := by
    intro h
    exact (not_le_of_gt lt) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have mn := neq mp (mk.trans kq)
  have kn := neq (by omega : 0<k) kq
  have pn : ((P k : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have := (divisorIff qp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  let z := -(k : ZMod q) * ((m : ZMod q) * (P k : ℕ))⁻¹
  let j : Fin q := ⟨z.val, ZMod.val_lt _⟩
  have castj : (j.val : ZMod q) = z := ZMod.natCast_zmod_val _
  have jn : (j.val : ZMod q) ≠ 0 := by
    rw [castj]
    exact mul_ne_zero (neg_ne_zero.mpr kn) (inv_ne_zero (mul_ne_zero mn pn))
  have root : (k : ZMod q)+j.val*((m : ZMod q)*(P k : ℕ))=0 := by
    rw [castj]
    dsimp [z]
    field_simp
    <;> ring
  have dv : q ∣ k+j.val*(m*P k) := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    exact root
  refine ⟨j,dv,?_,?_,?_⟩
  · intro t ht
    have troot := (ZMod.natCast_eq_zero_iff _ _).mpr ht
    push_cast at troot
    have eq : (t.val : ZMod q) = (j.val : ZMod q) := by
      apply mul_right_cancel₀ (mul_ne_zero mn pn)
      linear_combination troot-root
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt t.isLt,ZMod.val_natCast_of_lt j.isLt]
      using congrArg ZMod.val eq
  · have formula : -(k : ZMod q)*((j.val : ZMod q)*(P k : ℕ))⁻¹ = (m : ZMod q) := by
      field_simp
      linear_combination -root
    change (-(k : ZMod q)*((j.val : ZMod q)*(P k : ℕ))⁻¹).val=m
    rw [formula, ZMod.val_natCast_of_lt (mk.trans kq)]
  · intro prime
    by_contra! lt
    have hprime := prime j.val lt
    have jp : 0<j.val := by
      by_contra! h
      have e : j.val=0 := by omega
      simp [e] at jn
    have lower : P k ≤ j.val*(m*P k) := by
      calc P k ≤ m*P k := Nat.le_mul_of_pos_left _ mp
           _ ≤ j.val*(m*P k) := Nat.le_mul_of_pos_left _ jp
    have high := near k hk
    rcases hprime.eq_one_or_self_of_dvd q dv with h|h
    · exact qp.ne_one h
    · change q ≤ P k+1 at high
      omega

end PrimeGapRows

theorem OMA.solution : OMA.R_oeis_a227282_R1_H2_R2.H2 := by
  intro k hk hp
  let q := PrimeGapRows.Q k
  let P := PrimeGapRows.P k
  let row := PrimeGapRows.row k
  let S := (Ico 1 k).filter fun m => ∀ i : Fin k, (k+i.val*(m*P)).Prime
  have near := PrimeGapRows.near k hk
  have strict : PrimeGapRows.Q k < k+PrimeGapRows.P k := by omega
  refine ⟨near,strict,PrimeGapRows.productPrime hp,fun _ _ h => PrimeGapRows.wholeDvd h,
    fun _ mp mk => PrimeGapRows.recover hk mp mk,?_⟩
  change S.card ≤ q-k
  have sub : S ⊆ (Ico k q).image row := by
    intro m hm
    obtain ⟨bounds,pr⟩ := mem_filter.mp hm
    obtain ⟨mp,mk⟩ := mem_Ico.mp bounds
    obtain ⟨j,_,_,formula,gap⟩ := PrimeGapRows.recover hk mp mk
    exact mem_image.mpr ⟨j.val,mem_Ico.mpr ⟨gap (fun i hi => pr ⟨i,hi⟩),j.isLt⟩,formula⟩
  calc S.card ≤ ((Ico k q).image row).card := card_le_card sub
       _ ≤ (Ico k q).card := card_image_le
       _ = q-k := Nat.card_Ico _ _
