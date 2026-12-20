import OMAReductions.R_oeis_a092131_R1

/-!
# Finite covers and reflection in the dual Sierpiński problem

For p=k·2^m+1 prime, reflect the exponent modulo periods of the other
covering primes and modulo p². On an entire progression only p can divide
the additive term among the prescribed primes, and its valuation is one.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a092131_R1_H2_R1
open Finset

/-- The local-to-global case: the additive sequence has terms arbitrarily far
out avoiding every prescribed finite set of odd primes. -/
def H1 : Prop := ∀ k : ℕ, 71 < k → Odd k →
    (∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime) →
    (∀ (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ Odd q) → ∀ N : ℕ,
       ∃ n : ℕ, N ≤ n ∧ ∀ q ∈ F, ¬q ∣ 2^n+k) →
    ∃ n : ℕ, 2 ≤ n ∧ (2^n+k).Prime

/-- Finite-cover case. Inspect one period, then compare two finite lists of
values in the same irredundant prime set. Each prime must also pass the
period test furnished by all the other primes. B bounds the listed primes. -/
def H2 : Prop := ∀ (k B D : ℕ) (F : Finset ℕ), 71 < k → Odd k → 0 < D →
    (∀ q ∈ F, q.Prime ∧ Odd q ∧ q ≤ B ∧ 2^D ≡ 1 [MOD q]) →
    (∀ r < D, ∃ q ∈ F, q ∣ 2^r+k) →
    (∀ q ∈ F, ∃ r < D, q ∣ 2^r+k ∧ ∀ s ∈ F, s ∣ 2^r+k → s=q) →
    (∀ q ∈ F, ∀ t ≤ D, (∀ s ∈ F, s≠q → 2^t ≡ 1 [MOD s]) → 2^t ≡ 1 [MOD q]) →
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ k*2^m+1 ∈ F) →
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ B ∧ 2^n+k ∈ F

/-- Every specified prime witness persists to exact first order along a
progression, while all other prescribed odd primes are absent. -/
def H3 : Prop := ∀ (k m : ℕ), 1 ≤ m → (k*2^m+1).Prime →
    ∀ (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ Odd q) → ∀ N : ℕ,
    ∃ a d : ℕ, N ≤ a ∧ 0 < d ∧ ∀ t : ℕ,
      let p := k*2^m+1
      let v := 2^(a+d*t)+k
      p ∣ v ∧ ¬p^2 ∣ v ∧ ∀ q ∈ F, q ∣ v ↔ q=p

theorem period_multiple {x d Q : ℕ} (h : x^d ≡ 1 [MOD Q]) (t : ℕ) :
    x^(d*t) ≡ 1 [MOD Q] := by simpa only [pow_mul,one_pow] using h.pow t

/-- A common period for any finite collection of positive odd moduli. -/
theorem common_period (F : Finset ℕ) (odds : ∀ q ∈ F, Odd q) :
    ∃ d : ℕ, 0 < d ∧ ∀ q ∈ F, 2^d ≡ 1 [MOD q] := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert q F fresh ih =>
    obtain ⟨d,hd,period⟩ := ih (fun s hs => odds s (mem_insert_of_mem hs))
    have oq := odds q (mem_insert_self _ _)
    have qp : 0 < q := by obtain ⟨x,hx⟩ := oq; omega
    have tot := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr oq)
    refine ⟨d*q.totient,Nat.mul_pos hd (Nat.totient_pos.mpr qp),?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · rw [Nat.mul_comm]; exact period_multiple tot d
    · exact period_multiple (period _ hs) _

/-- If n+m is a period, multiplication by 2^m converts the additive
term into the multiplicative term modulo Q. -/
theorem reflection {d m n Q : ℕ} (k : ℕ) (period : 2^d ≡ 1 [MOD Q]) (div : d ∣ n+m) :
    2^m*(2^n+k) ≡ k*2^m+1 [MOD Q] := by
  obtain ⟨t,eq⟩ := div
  have h : 2^(n+m) ≡ 1 [MOD Q] := eq ▸ period_multiple period t
  calc
    2^m*(2^n+k) = k*2^m+2^(n+m) := by rw [pow_add]; ring
    _ ≡ k*2^m+1 [MOD Q] := h.add_left _

/-- If q divides a reflected additive term, it divides the source witness. -/
theorem reflected_divisor {k n m Q : ℕ} (h : 2^m*(2^n+k) ≡ k*2^m+1 [MOD Q])
    (q : ℕ) (qQ : q ∣ Q) (div : q ∣ 2^n+k) : q ∣ k*2^m+1 :=
  (h.dvd_iff qQ).mp (dvd_mul_of_dvd_right div _)

/-- Adding a full number of periods preserves divisibility, including at
the residue zero. -/
theorem reduce_residue {q D : ℕ} (period : 2^D ≡ 1 [MOD q]) (k n : ℕ) :
    2^n+k ≡ 2^(n%D)+k [MOD q] := by
  have lift := (period_multiple period (n/D)).mul_left (2^(n%D))
  apply Nat.ModEq.add_right
  simpa only [←pow_add,Nat.mod_add_div,mul_one] using lift

/-- Eventual coverage is equivalent to covering a single complete period. -/
theorem tail_iff_period {k D : ℕ} (F : Finset ℕ) (hd : 0 < D)
    (per : ∀ q ∈ F, 2^D ≡ 1 [MOD q]) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ q ∈ F, q ∣ 2^n+k) ↔
    (∀ r < D, ∃ q ∈ F, q ∣ 2^r+k) := by
  constructor
  · rintro ⟨N,all⟩ r hr
    let n := r+D*N
    have large : N ≤ n := by
      have h := Nat.mul_le_mul_right N (show 1 ≤ D by omega)
      dsimp [n]; omega
    obtain ⟨q,hq,dvd⟩ := all n large
    have eq : n%D=r := by simp [n,Nat.add_mod,Nat.mod_eq_of_lt hr]
    have mod := reduce_residue (per q hq) k n
    rw [eq] at mod
    exact ⟨q,hq,(mod.dvd_iff (dvd_refl _)).mp dvd⟩
  · intro cover
    refine ⟨0,?_⟩; intro n _
    obtain ⟨q,hq,dvd⟩ := cover (n%D) (Nat.mod_lt _ hd)
    exact ⟨q,hq,((reduce_residue (per q hq) k n).dvd_iff (dvd_refl _)).mpr dvd⟩

/-- Exact divisibility is reflected for every odd prime, in either direction. -/
theorem reflected_iff {k m n D q : ℕ} (qp : q.Prime) (odd : Odd q)
    (period : 2^D ≡ 1 [MOD q]) (sum : D ∣ n+m) :
    q ∣ 2^n+k ↔ q ∣ k*2^m+1 := by
  have r := reflection k period sum
  refine ⟨reflected_divisor r q (dvd_refl _),?_⟩
  intro h
  have prod := (r.dvd_iff (dvd_refl _)).mpr h
  rcases qp.dvd_mul.mp prod with bad|hit
  · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow bad)
    obtain ⟨t,ht⟩ := odd; omega
  · exact hit

/-- On the reflected residue classes the same finite set of odd primes
covers the additive sequence exactly when it covers the multiplicative one. -/
theorem finite_duality {k D : ℕ} (F : Finset ℕ) (hd : 0 < D)
    (good : ∀ q ∈ F, q.Prime ∧ Odd q ∧ 2^D ≡ 1 [MOD q]) :
    (∀ r < D, ∃ q ∈ F, q ∣ 2^r+k) ↔ (∀ r < D, ∃ q ∈ F, q ∣ k*2^r+1) := by
  have neg (r : ℕ) (hr : r < D) : ∃ s < D, D ∣ s+r := by
    by_cases eq : r=0
    · exact ⟨0,hd,by simp [eq]⟩
    · exact ⟨D-r,by omega,by rw [Nat.sub_add_cancel (by omega : r ≤ D)]⟩
  constructor
  · intro c r hr
    obtain ⟨s,hs,d⟩ := neg r hr
    obtain ⟨q,hq,hit⟩ := c s hs
    obtain ⟨qp,qo,per⟩ := good q hq
    exact ⟨q,hq,(reflected_iff qp qo per d).mp hit⟩
  · intro c r hr
    obtain ⟨s,hs,d⟩ := neg r hr
    obtain ⟨q,hq,hit⟩ := c s hs
    obtain ⟨qp,qo,per⟩ := good q hq
    rw [Nat.add_comm] at d
    exact ⟨q,hq,(reflected_iff qp qo per d).mpr hit⟩

/-- The zero residue rules out any finite odd-prime cover if k+1 is a
power of two. -/
theorem no_cover_power_two {k a : ℕ} (shape : k+1=2^a) (F : Finset ℕ)
    (good : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ q ∈ F, ¬q ∣ 2^n+k := by
  obtain ⟨D,hd,pd⟩ := common_period F (fun q hq => (good q hq).2)
  intro N
  by_contra! bounded
  obtain ⟨q,hq,dvd⟩ := (tail_iff_period F hd pd).mp ⟨N,bounded⟩ 0 hd
  have div : q ∣ 2^a := by simpa [pow_zero,Nat.add_comm,←shape] using dvd
  have eq := (Nat.prime_dvd_prime_iff_eq (good q hq).1 Nat.prime_two).mp ((good q hq).1.dvd_of_dvd_pow div)
  obtain ⟨w,hw⟩ := (good q hq).2; omega

/-- A finite tail cover contains every prime witness in the reflected
sequence, regardless of the starting point of the cover. -/
theorem forced_witness (step : H3) {k m N : ℕ} (hm : 1 ≤ m) (pp : (k*2^m+1).Prime)
    (F : Finset ℕ) (fp : ∀ q ∈ F, q.Prime ∧ Odd q)
    (tail : ∀ n : ℕ, N ≤ n → ∃ q ∈ F, q ∣ 2^n+k) : k*2^m+1 ∈ F := by
  obtain ⟨a,d,start,_,sequence⟩ := step k m hm pp F fp N
  obtain ⟨q,hq,dvd⟩ := tail a start
  have atA := sequence 0
  simp only [Nat.mul_zero,Nat.add_zero] at atA
  exact ((atA.2.2 q hq).mp dvd) ▸ hq

/-- Unbounded prime witnesses rule out a finite additive cover. -/
theorem rough_of_unbounded_witnesses (step : H3) {k : ℕ}
    (unbounded : ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ (k*2^m+1).Prime ∧ B < k*2^m+1)
    (F : Finset ℕ) (fp : ∀ q ∈ F, q.Prime ∧ Odd q) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ q ∈ F, ¬q ∣ 2^n+k := by
  classical
  by_contra! tail
  obtain ⟨m,hm,prime,large⟩ := unbounded (F.sup id)
  have member := forced_witness step hm prime F fp tail
  exact (not_le_of_gt large) (Finset.le_sup (f := id) member)

/-- Redundant covering primes can be removed without changing the period.
Every prime left owns a residue at which it is the unique listed divisor. -/
theorem irredundant_core {k D : ℕ} (F : Finset ℕ)
    (cover : ∀ r < D, ∃ q ∈ F, q ∣ 2^r+k) :
    ∃ T ⊆ F, (∀ r < D, ∃ q ∈ T, q ∣ 2^r+k) ∧
      ∀ q ∈ T, ∃ r < D, q ∣ 2^r+k ∧ ∀ s ∈ T, s ∣ 2^r+k → s=q := by
  classical
  let family := F.powerset.filter (fun T => ∀ r < D, ∃ q ∈ T, q ∣ 2^r+k)
  have mem (T : Finset ℕ) : T ∈ family ↔ T ⊆ F ∧ ∀ r < D, ∃ q ∈ T, q ∣ 2^r+k := by
    simp [family]
  obtain ⟨T,tm,small⟩ := Finset.exists_min_image family Finset.card ⟨F,(mem F).mpr ⟨Finset.Subset.rfl,cover⟩⟩
  obtain ⟨tf,tc⟩ := (mem T).mp tm
  refine ⟨T,tf,tc,?_⟩
  intro q hq
  by_contra! none
  have rest : T.erase q ∈ family := by
    apply (mem _).mpr
    refine ⟨(Finset.erase_subset _ _).trans tf,?_⟩
    intro r hr
    obtain ⟨s,hs,div⟩ := tc r hr
    by_cases eq : s=q
    · subst s
      obtain ⟨u,hu,ud,ne⟩ := none r hr div
      exact ⟨u,Finset.mem_erase.mpr ⟨ne,hu⟩,ud⟩
    · exact ⟨s,Finset.mem_erase.mpr ⟨eq,hs⟩,div⟩
  have le := small _ rest
  have card := Finset.card_erase_add_one hq
  omega

/-- No prime in an irredundant cover can contribute a new factor to the
least common multiple of the multiplicative orders of 2. Any common
period of the other primes already works for the omitted prime. -/
theorem period_redundancy {k D : ℕ} (F : Finset ℕ) (hd : 0 < D)
    (per : ∀ q ∈ F, 2^D ≡ 1 [MOD q]) (cover : ∀ r < D, ∃ q ∈ F, q ∣ 2^r+k)
    (privateRows : ∀ q ∈ F, ∃ r < D, q ∣ 2^r+k ∧ ∀ s ∈ F, s ∣ 2^r+k → s=q)
    {q : ℕ} (hq : q ∈ F) (t : ℕ) (other : ∀ s ∈ F, s≠q → 2^t ≡ 1 [MOD s]) :
    2^t ≡ 1 [MOD q] := by
  obtain ⟨r,hr,first,uniq⟩ := privateRows q hq
  obtain ⟨s,hs,div⟩ := cover ((r+t)%D) (Nat.mod_lt _ hd)
  have here := ((reduce_residue (per s hs) k (r+t)).dvd_iff (dvd_refl s)).mpr div
  have eq : s=q := by
    by_contra ne
    have shift : 2^(r+t)+k ≡ 2^r+k [MOD s] := by
      have mul := (other s hs ne).mul_left (2^r)
      apply Nat.ModEq.add_right
      simpa only [pow_add,mul_one] using mul
    exact ne (uniq s hs ((shift.dvd_iff (dvd_refl s)).mp here))
  subst s
  have compare : 2^(r+t)+k ≡ 2^r+k [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr here).trans (Nat.modEq_zero_iff_dvd.mpr first).symm
  have drop := compare.add_right_cancel' k
  have dj : D-r+r=D := Nat.sub_add_cancel (by omega)
  calc
    2^t ≡ 2^D*2^t [MOD q] := by simpa only [one_mul] using ((per q hq).mul_right (2^t)).symm
    _ = 2^(D-r)*2^(r+t) := by
      rw [←pow_add,←pow_add]; congr 1; omega
    _ ≡ 2^(D-r)*2^r [MOD q] := drop.mul_left _
    _ = 2^D := by rw [←pow_add,dj]
    _ ≡ 1 [MOD q] := per q hq

/-- The finite comparison is also necessary: an additive prime already
appearing in any residue belongs to the covering set, even before the
putative start of the cover. -/
theorem finite_comparison_of_target (target : OMA.R_oeis_a092131_R1.H2) : H2 := by
  intro k B D F hk odd hd info cover _ _ witness
  obtain ⟨m,hm,_,hit⟩ := witness
  obtain ⟨n,hn,prime⟩ := target k hk odd ⟨m,hm,(info _ hit).1⟩
  obtain ⟨q,hq,dvd⟩ := cover (n%D) (Nat.mod_lt _ hd)
  have div := ((reduce_residue (info q hq).2.2.2 k n).dvd_iff (dvd_refl q)).mpr dvd
  have eq := (Nat.prime_dvd_prime_iff_eq (info q hq).1 prime).mp div
  have bound := (info q hq).2.2.1
  have grow : n < 2^n := Nat.lt_two_pow_self
  exact ⟨n,hn,by omega,eq ▸ hq⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a092131_R1.H2 := by
  intro localCase finiteCase progression k hk odd witness
  classical
  by_cases rough : ∀ (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ Odd q) → ∀ N : ℕ,
       ∃ n : ℕ, N ≤ n ∧ ∀ q ∈ F, ¬q ∣ 2^n+k
  · exact localCase k hk odd witness rough
  push Not at rough
  obtain ⟨F,fp,N,all⟩ := rough
  obtain ⟨m,hm,prime⟩ := witness
  obtain ⟨D,hd,per⟩ := common_period F (fun q hq => (fp q hq).2)
  have cover := (tail_iff_period F hd per).mp ⟨N,all⟩
  obtain ⟨T,sub,tc,privateRows⟩ := irredundant_core F cover
  have tp (q : ℕ) (hq : q ∈ T) := fp q (sub hq)
  let B := T.sup id
  have bounded {q : ℕ} (h : q ∈ T) : q ≤ B := Finset.le_sup (f := id) h
  have info (q : ℕ) (hq : q ∈ T) := And.intro (tp q hq).1
    (And.intro (tp q hq).2 (And.intro (bounded hq) (per q (sub hq))))
  obtain ⟨N',tail⟩ := (tail_iff_period T hd (fun q hq => per q (sub hq))).mpr tc
  have member := forced_witness progression hm prime T tp tail
  have bnd := bounded member
  have exp : m < 2^m := Nat.lt_two_pow_self
  have grow : 2^m ≤ k*2^m := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^m) (show 1 ≤ k by omega)
  have inp : ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ k*2^m+1 ∈ T := ⟨m,hm,by omega,member⟩
  obtain ⟨n,hn,_,mem⟩ := finiteCase k B D T hk odd hd info tc privateRows
    (fun q hq t _ other => period_redundancy T hd (fun s hs => per s (sub hs)) tc privateRows hq t other) inp
  exact ⟨n,hn,(tp _ mem).1⟩

end OMA.R_oeis_a092131_R1_H2_R1
