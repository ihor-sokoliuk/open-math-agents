import OMAReductions.R_oeis_a152763_R1_H1_R1

/-! Periodic second-carry certificates for primes 23, 29 and 47 cover 25,876
of 106,260 exponent classes. On the complement, squarefreeness converts
the search for a carry into a search for an odd prime-power quotient.
Credit: @ihor-sokoliuk. -/
namespace OMA.R_oeis_a152763_R1_H1_R1_H1_R1


private theorem reducePower {b d L : ℕ} (period : b^L ≡ 1 [MOD d]) (k : ℕ) :
    b^k ≡ b^(k%L) [MOD d] := by
  have eqn : L*(k/L) + k%L = k := Nat.div_add_mod k L
  calc
    b^k = b^(L*(k/L) + k%L) := congrArg (b^·) eqn.symm
    _ = (b^L)^(k/L) * b^(k%L) := by rw [pow_add, pow_mul]
    _ ≡ 1^(k/L) * b^(k%L) [MOD d] := (period.pow _).mul_right _
    _ = _ := by simp

private theorem liftPower {b d L k t : ℕ} (period : b^L ≡ 1 [MOD d])
    (h : k ≡ t [MOD L]) : b^k ≡ b^t [MOD d] := by
  exact (reducePower period k).trans ((show k%L=t%L from h) ▸ (reducePower period t).symm)

/-- A residue of 2^k modulo a prime power certifies both the divisor and the carry. -/
theorem carry_of_residue {p i k x : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hx : 2^k % p^i = x) (hm : 2*x ≡ 3 [MOD p])
    (hlo : 2 ≤ x) (hcarry : p^i ≤ 2*(x-2)) :
    let m := 2^(k+1)-3
    let n := 2^k-2
    p ∈ m.primeFactors ∧ i ≤ Nat.log p (n+n) ∧ p^i ≤ 2*(n%p^i) := by
  have hxmod : 2^k ≡ x [MOD p^i] := (Nat.mod_modEq _ _).symm.trans (hx ▸ Nat.ModEq.rfl)
  have hm' := ((hxmod.of_dvd (dvd_pow_self p hi.ne')).mul_left 2).trans hm
  have hd := hm'.symm.dvd'
  have hle := Nat.mod_le (2^k) (p^i)
  have he : (2^k-2)%p^i = x-2 := by
    rw [← Nat.mod_sub_of_le (show 2 ≤ 2^k % p^i by omega), hx]
  dsimp only
  rw [pow_succ, Nat.mul_comm (2^k) 2]
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩, ?_, he ▸ hcarry⟩
  apply Nat.le_log_of_pow_le hp.one_lt
  omega


set_option maxRecDepth 8192 in
private theorem table29 : ∀ r : Fin 84, r.val ∈ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ) →
    let x := 2^(4*2^r.val%812)%841
    (2*x)%29=3 ∧ 423 ≤ x := by decide +kernel

set_option maxRecDepth 8192 in
theorem carry29 (j : ℕ) (hj : 2 ≤ j) (hg : (j-2)%84 ∈ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ)) :
    let k := 2^j
    let m := 2^(k+1)-3
    let n := 2^k-2
    29 ∈ m.primeFactors ∧ 2 ≤ Nat.log 29 (n+n) ∧
      29^2 ≤ 2*(n % 29^2) := by
  let r := (j-2)%84
  let t := (4*2^r)%812
  let x := 2^t%841
  have hc := table29 ⟨r, Nat.mod_lt _ (by decide +kernel)⟩ hg
  change (2*x)%29=3 ∧ 423 ≤ x at hc
  have e : 2^j = 4*2^(j-2) := by
    conv_lhs => rw [show j = 2+(j-2) by omega, pow_add]
    rfl
  have hK : 2^j ≡ t [MOD 812] := by
    rw [e]
    have h := (reducePower (show 2^84 ≡ 1 [MOD 203] by decide +kernel) (j-2)).mul_left' 4
    exact h.trans (Nat.mod_modEq _ _).symm
  have hX := liftPower (show 2^812 ≡ 1 [MOD 841] by decide +kernel) hK
  change 2^(2^j)%841 = x at hX
  exact carry_of_residue (by decide +kernel : Nat.Prime 29) (by decide +kernel : 0 < 2) hX
    (show (2*x)%29 = 3%29 from hc.1) (by omega) (by norm_num; omega)

private theorem certifyTable {p L T j : ℕ} {classes : List ℕ}
    (hp : p.Prime) (hT : 0 < T) (inner : 2^T ≡ 1 [MOD L])
    (outer : 2^L ≡ 1 [MOD p^2]) (good : j%T ∈ classes)
    (table : ∀ r : Fin T, r.val ∈ classes →
      let x := 2^(2^r.val%L)%p^2
      2*x ≡ 3 [MOD p] ∧ 2 ≤ x ∧ p^2 ≤ 2*(x-2)) :
    let k := 2^j
    let m := 2^(k+1)-3
    let n := 2^k-2
    p ∈ m.primeFactors ∧ 2 ≤ Nat.log p (n+n) ∧ p^2 ≤ 2*(n%p^2) := by
  let r : Fin T := ⟨j%T, Nat.mod_lt _ hT⟩
  have hK := (reducePower inner j).trans (Nat.mod_modEq _ _).symm
  have hX := liftPower outer hK
  have hx := table r good
  exact carry_of_residue hp (by decide +kernel : 0 < 2) (show 2^(2^j) % p^2 = _ from hX)
    hx.1 hx.2.1 hx.2.2


set_option maxRecDepth 8192 in
theorem carry23 (j : ℕ) (hg : j%110 ∈ ([7,17,37,47,77,97,107] : List ℕ)) :
    let k := 2^j
    let m := 2^(k+1)-3
    let n := 2^k-2
    23 ∈ m.primeFactors ∧ 2 ≤ Nat.log 23 (n+n) ∧ 23^2 ≤ 2*(n%23^2) := by
  exact certifyTable (L := 253) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg (by decide +kernel)

set_option maxRecDepth 8192 in
theorem carry47 (j : ℕ) (hg : j%253 ∈ ([39,72,83,138,171,193,204,226,248] : List ℕ)) :
    let k := 2^j
    let m := 2^(k+1)-3
    let n := 2^k-2
    47 ∈ m.primeFactors ∧ 2 ≤ Nat.log 47 (n+n) ∧ 47^2 ≤ 2*(n%47^2) := by
  exact certifyTable (L := 1081) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg (by decide +kernel)


private theorem doubled_decomposition (n d : ℕ) :
    2*n+1 = (2*(n%d)+1) + (2*(n/d))*d := by
  have eqn := Nat.mod_add_div n d
  calc
    2*n+1 = 2*(n%d+d*(n/d))+1 := by rw [eqn]
    _ = _ := by ring

theorem carry_iff_odd_quotient {n d : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ 2*n+1) :
    d ≤ 2*(n%d) ↔ Odd ((2*n+1)/d) := by
  have hdecomp := doubled_decomposition n d
  have hq : (2*n+1)/d = (2*(n%d)+1)/d + 2*(n/d) := by
    rw [hdecomp,Nat.add_mul_div_right _ _ hd]
  have hr := Nat.mod_lt n hd
  have hne : 2*(n%d)+1 ≠ d := by
    intro he
    apply hnd
    rw [hdecomp, he]
    exact dvd_add (dvd_refl _) (dvd_mul_left _ _)
  by_cases h : d ≤ 2*(n%d)
  · have h1 : (2*(n%d)+1)/d = 1 := (Nat.div_eq_iff hd).mpr (by constructor <;> omega)
    exact ⟨fun _ => ⟨n/d, by omega⟩, fun _ => h⟩
  · have h0 : (2*(n%d)+1)/d = 0 := Nat.div_eq_of_lt (by omega)
    constructor
    · exact fun hh => (h hh).elim
    · rintro ⟨a,ha⟩
      omega

theorem prime_power_witness {p i n : ℕ} (hp : p.Prime) (hi : 2 ≤ i)
    (hs : Squarefree (2*n+1)) (hodd : Odd ((2*n+1)/p^i)) :
    i ≤ Nat.log p (n+n) ∧ p^i ≤ 2*(n%p^i) := by
  have hnd : ¬ p^i ∣ 2*n+1 := by
    intro h
    have h2 := (pow_dvd_pow p hi).trans h
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using h2)
  have carry := (carry_iff_odd_quotient (pow_pos hp.pos _) hnd).mpr hodd
  exact ⟨Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p^i); omega), carry⟩


/-- No prime from the table divides the multiplier. Find an odd base-p truncation. -/
def H1 : Prop := ∀ j : ℕ, 2 ≤ j → ((j-2)%84 ∉ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ) ∧
   j%110 ∉ ([7,17,37,47,77,97,107] : List ℕ) ∧
   j%253 ∉ ([39,72,83,138,171,193,204,226,248] : List ℕ)) →
  let k := 2^j
  let m := 2^(k+1)-3
  Squarefree m → m.divisors.card = k → (∀ p ∈ m.primeFactors, ¬(p = 23 ∨ p = 29 ∨ p = 47)) →
  ∃ p ∈ m.primeFactors, (∃ i : ℕ, 2 ≤ i ∧ Odd (m/p^i))

/-- A tabulated prime divides the multiplier, but all its truncations, and those of any
other tabulated prime divisor, are even. Find a witness among the remaining factors. -/
def H2 : Prop := ∀ j : ℕ, 2 ≤ j → ((j-2)%84 ∉ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ) ∧
   j%110 ∉ ([7,17,37,47,77,97,107] : List ℕ) ∧
   j%253 ∉ ([39,72,83,138,171,193,204,226,248] : List ℕ)) →
  let k := 2^j
  let m := 2^(k+1)-3
  Squarefree m → m.divisors.card = k → (∃ p ∈ m.primeFactors, (p = 23 ∨ p = 29 ∨ p = 47)) →
  (∀ p ∈ m.primeFactors, (p = 23 ∨ p = 29 ∨ p = 47) → ¬(∃ i : ℕ, 2 ≤ i ∧ Odd (m/p^i))) →
  ∃ p ∈ m.primeFactors, ¬(p = 23 ∨ p = 29 ∨ p = 47) ∧ (∃ i : ℕ, 2 ≤ i ∧ Odd (m/p^i))

theorem main : H1 → H2 → OMA.R_oeis_a152763_R1_H1_R1.H1 := by
  intro hone htwo k hk ⟨j,hj⟩
  subst k
  dsimp only
  intro hs hc
  have hj : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> contradiction
  by_cases h29 : (j-2)%84 ∈ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ)
  · obtain ⟨hp,hl,hw⟩ := carry29 j hj h29
    exact ⟨29,hp,2,by decide +kernel,hl,hw⟩
  by_cases h23 : j%110 ∈ ([7,17,37,47,77,97,107] : List ℕ)
  · obtain ⟨hp,hl,hw⟩ := carry23 j h23
    exact ⟨23,hp,2,by decide +kernel,hl,hw⟩
  by_cases h47 : j%253 ∈ ([39,72,83,138,171,193,204,226,248] : List ℕ)
  · obtain ⟨hp,hl,hw⟩ := carry47 j h47
    exact ⟨47,hp,2,by decide +kernel,hl,hw⟩
  have hu : ((j-2)%84 ∉ ([3,6,12,15,18,21,33,45,54,57,60,63,75,81] : List ℕ) ∧
   j%110 ∉ ([7,17,37,47,77,97,107] : List ℕ) ∧
   j%253 ∉ ([39,72,83,138,171,193,204,226,248] : List ℕ)) := ⟨h29,h23,h47⟩
  let m := 2^(2^j+1)-3
  let n := 2^(2^j)-2
  have he : m = 2*n+1 := by
    dsimp [m,n]
    rw [pow_succ]
    have hsize : 2 ≤ 2^(2^j) := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by positivity))
    omega
  have hex : ∃ p ∈ m.primeFactors, (∃ i : ℕ, 2 ≤ i ∧ Odd (m/p^i)) := by
    by_cases ha : ∃ p ∈ m.primeFactors, (p = 23 ∨ p = 29 ∨ p = 47)
    · by_cases hb : ∃ p ∈ m.primeFactors, (p = 23 ∨ p = 29 ∨ p = 47) ∧ (∃ i : ℕ, 2 ≤ i ∧ Odd (m/p^i))
      · obtain ⟨p,hp,_,ho⟩ := hb
        exact ⟨p,hp,ho⟩
      · obtain ⟨p,hp,_,ho⟩ := htwo j hj hu hs hc ha
          (fun p hp hsmall hodd => hb ⟨p,hp,hsmall,hodd⟩)
        exact ⟨p,hp,ho⟩
    · exact hone j hj hu hs hc (fun p hp hsmall => ha ⟨p,hp,hsmall⟩)
  obtain ⟨p,hp,i,hi,ho⟩ := hex
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hw := prime_power_witness (n := n) hprime hi (he ▸ (show Squarefree m from hs))
    (he ▸ ho)
  exact ⟨p,hp,i,by omega,hw⟩

end OMA.R_oeis_a152763_R1_H1_R1_H1_R1
