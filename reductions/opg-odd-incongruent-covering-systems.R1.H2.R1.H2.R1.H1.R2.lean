import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1
import Mathlib

/-!
# Repeated prime factors in an odd distinct cover

Credit: @ihor-sokoliuk

Choose a cover of minimum sum of moduli under the support and nonsquarefree
conditions. Lowering a modulus divisible by p² to its quotient by p preserves
the prime support. When a second nonsquarefree modulus remains, the quotient
must therefore already occur. In this case each nonsquarefree class is essential.

Starting with an integer covered only by m, we vary a digit at p while fixing
its residues simultaneously at all lower divisors of all moduli. At each level with p^e dividing
m all p children of the corresponding parent residue must be represented.
At maximum height e, the p distinct moduli so obtained have disjoint chains
of e moduli in the cover.
-/

namespace OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1_H1_R2

/-- Remove the p-part of a modulus below the cutoff. -/
lemma lower_factor {p : ℕ} (hp : p.Prime) (e n : ℕ) (hn : ¬ p ^ (e+1) ∣ n) :
    ∃ b, p.Coprime b ∧ n ∣ p ^ e * b := by
  induction e generalizing n with
  | zero =>
    rw [pow_one] at hn
    exact ⟨n,hp.coprime_iff_not_dvd.mpr hn,by simp⟩
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk : ¬ p ^ (e+1) ∣ k := by
        intro d
        apply hn
        rw [pow_succ']
        exact Nat.mul_dvd_mul (dvd_refl _) d
      obtain ⟨b,hb,d⟩ := ih k hk
      exact ⟨b,hb,by rw [pow_succ',mul_assoc]; exact Nat.mul_dvd_mul (dvd_refl _) d⟩
    · exact ⟨n,hp.coprime_iff_not_dvd.mpr h,dvd_mul_left _ _⟩

/-- One common step of the desired size modulo p^(e+1), divisible by every
modulus not divisible by p^(e+1). -/
lemma common_step (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ d : ℤ, d ≡ (p : ℤ) ^ e [ZMOD (p : ℤ) ^ (e+1)] ∧
      ∀ n ∈ S, ¬ p ^ (e+1) ∣ n → (n : ℤ) ∣ d := by
  classical
  have aux (n : ℕ) : ∃ b, p.Coprime b ∧ (¬ p ^ (e+1) ∣ n → n ∣ p ^ e * b) := by
    by_cases h : p ^ (e+1) ∣ n
    · exact ⟨1,by simp,fun no => (no h).elim⟩
    obtain ⟨b,c,d⟩ := lower_factor hp e n h
    exact ⟨b,c,fun _ => d⟩
  choose f hf using aux
  let B := ∏ n ∈ S, f n
  have cop : p.Coprime B := Nat.Coprime.prod_right fun n _ => (hf n).1
  have eqn := Nat.gcd_eq_gcd_ab p B
  rw [show p.gcd B = 1 from cop,Nat.cast_one] at eqn
  refine ⟨(p : ℤ)^e * B * p.gcdB B, Int.modEq_iff_dvd.mpr ?_, ?_⟩
  · refine ⟨p.gcdA B, ?_⟩
    rw [pow_succ]
    linear_combination (p : ℤ)^e * eqn
  · intro n hn hd
    have d : n ∣ p ^ e * B := ((hf n).2 hd).trans
      (Nat.mul_dvd_mul (dvd_refl _) (Finset.dvd_prod_of_mem f hn))
    exact dvd_mul_of_dvd_left (by exact_mod_cast d : (n : ℤ) ∣ (p : ℤ)^e * B) _

/-- Every possible digit over a given lower residue is represented by a class
whose modulus contains the entire power. Every divisor of that new modulus
below the cutoff agrees with the original private integer. -/
lemma children {S : Finset ℕ} {a : ℕ → ℤ} {p e m : ℕ}
    (hp : p.Prime) (hm : p ^ (e+1) ∣ m)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (pos : ∀ n ∈ S, 0 < n) {x : ℤ} (hx : x ≡ a m [ZMOD (m : ℤ)])
    (only : ∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m) (t : ℕ) :
    ∃ n ∈ S, p ^ (e+1) ∣ n ∧ a n ≡ a m + (p : ℤ)^e * t [ZMOD (p : ℤ)^(e+1)] ∧
      ∀ c : ℕ, c ∣ n → ¬ p^(e+1) ∣ c → x ≡ a n [ZMOD (c : ℤ)] := by
  obtain ⟨d,hd,hfix⟩ := common_step (S.biUnion Nat.divisors) hp e
  obtain ⟨n,hn,hit⟩ := cov (x + d * t)
  have agree : ∀ c : ℕ, c ∣ n → ¬ p^(e+1) ∣ c → x ≡ a n [ZMOD (c : ℤ)] := by
    intro c cn no
    have mem : c ∈ S.biUnion Nat.divisors := Finset.mem_biUnion.mpr
      ⟨n,hn,Nat.mem_divisors.mpr ⟨cn,(pos n hn).ne'⟩⟩
    have stay : x ≡ x + d * t [ZMOD (c : ℤ)] := by
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (hfix c mem no) _
    exact stay.trans (hit.of_dvd (by exact_mod_cast cn))
  have hi : p ^ (e+1) ∣ n := by
    by_contra no
    exact no ((only n hn (agree n (dvd_refl n) no)).symm ▸ hm)
  have h1 : a n ≡ x + d * t [ZMOD (p : ℤ)^(e+1)] := hit.symm.of_dvd (by exact_mod_cast hi)
  have h2 : x ≡ a m [ZMOD (p : ℤ)^(e+1)] := hx.of_dvd (by exact_mod_cast hm)
  exact ⟨n,hn,hi,h1.trans (h2.add (hd.mul_right _)),agree⟩

lemma children_count {S : Finset ℕ} {a : ℕ → ℤ} {p e m : ℕ}
    (hp : p.Prime) (hm : p ^ (e+1) ∣ m)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (pos : ∀ n ∈ S, 0 < n)
    (priv : ∃ x : ℤ, x ≡ a m [ZMOD (m : ℤ)] ∧
      ∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m) :
    p ≤ (S.filter (fun n => p ^ (e+1) ∣ n)).card := by
  obtain ⟨x,hx,only⟩ := priv
  choose f hf using children hp hm cov pos hx only
  have inj : Set.InjOn f ↑(Finset.range p) := by
    intro i hi j hj he
    have h := (hf i).2.2.1
    rw [he] at h
    have heq := h.symm.trans (hf j).2.2.1
    rw [pow_succ] at heq
    have hmul := Int.ModEq.add_left_cancel' _ heq
    have hmod : (i : ℤ) ≡ (j : ℤ) [ZMOD (p : ℤ)] :=
      Int.ModEq.mul_left_cancel' (show (p : ℤ)^e ≠ 0 by have := hp.pos; positivity) hmul
    have hmnat : i ≡ j [MOD p] := by
      unfold Int.ModEq at hmod
      rw [← Int.natCast_emod,← Int.natCast_emod] at hmod
      exact Int.ofNat_inj.mp hmod
    exact hmnat.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  simpa only [Finset.card_range] using (Finset.card_le_card_of_injOn
    (s := Finset.range p) (t := S.filter (fun n => p ^ (e+1) ∣ n)) f
    (fun i _ => Finset.mem_filter.mpr ⟨(hf i).1,(hf i).2.1⟩) inj)

/-- The distinct quotients of all top moduli form e disjoint layers. -/
lemma layer_count {S : Finset ℕ} {p e : ℕ}
    (hp : p.Prime) (pos : ∀ m ∈ S, 0 < m)
    (top : ∀ m ∈ S, ¬ p ^ (e+1) ∣ m)
    (down : ∀ m ∈ S, p^2 ∣ m → m / p ∈ S) :
    e * (S.filter (fun m => p ^ e ∣ m)).card ≤ S.card := by
  let T := S.filter (fun m => p ^ e ∣ m)
  have rung {m : ℕ} (hm : m ∈ T) (i : ℕ) (hi : i < e) :
      m / p ^ i ∈ S ∧ (m / p ^ i).factorization p + i = e ∧
        m / p ^ i * p ^ i = m := by
    obtain ⟨ms,d⟩ := Finset.mem_filter.mp hm
    have em : m.factorization p = e := by
      have h := hp.pow_dvd_iff_le_factorization (pos m ms).ne' |>.mp d
      have u : ¬ e+1 ≤ m.factorization p := fun h' =>
        top m ms ((hp.pow_dvd_iff_le_factorization (pos m ms).ne').mpr h')
      omega
    have parts (j : ℕ) (hj : j ≤ e) : (m / p ^ j).factorization p + j = e ∧
        m / p ^ j * p ^ j = m := by
      have mul := Nat.div_mul_cancel ((Nat.pow_dvd_pow p hj).trans d)
      have nz : m / p ^ j ≠ 0 := fun h => (pos m ms).ne' (by rw [← mul,h,zero_mul])
      have h := congrArg (fun x : ℕ => x.factorization p) mul
      rw [Nat.factorization_mul nz (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,em,
        hp.factorization_pow,Finsupp.single_eq_same] at h
      exact ⟨h,mul⟩
    refine ⟨?_,parts i hi.le⟩
    induction i with
    | zero => simpa using ms
    | succ i ih =>
      have h := ih (by omega)
      have f := (parts i (by omega)).1
      have dv : p ^ 2 ∣ m / p ^ i :=
        (hp.pow_dvd_iff_le_factorization (pos _ h).ne').mpr (by omega)
      rw [pow_succ,← Nat.div_div_eq_div_mul]
      exact down _ h dv
  let D := (Finset.range e) ×ˢ T
  let g : ℕ × ℕ → ℕ := fun x => x.2 / p ^ x.1
  have spec (x : ℕ × ℕ) (hx : x ∈ D) : g x ∈ S ∧ (g x).factorization p + x.1 = e ∧
      g x * p ^ x.1 = x.2 :=
    rung (Finset.mem_product.mp hx).2 x.1 (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
  have h : D.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn g (fun x hx => (spec x hx).1)
    intro x hx y hy he
    obtain ⟨_,a,b⟩ := spec x hx
    obtain ⟨_,c,d⟩ := spec y hy
    rw [he] at a b
    have hxy : x.1 = y.1 := Nat.add_left_cancel (a.trans c.symm)
    rw [hxy] at b
    exact Prod.ext hxy (b.symm.trans d)
  simpa only [D,T,Finset.card_product,Finset.card_range] using h

/-- Four consecutive integers beginning one past the class for modulus three
must be covered by four different moduli. -/
lemma four {S : Finset ℕ} {a : ℕ → ℤ}
    (odd : ∀ n ∈ S, Odd n ∧ 1 < n)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]) :
    4 ≤ S.card := by
  choose f hf using (fun i : ℕ => cov (a 3 + 1 + i))
  have diff {i j : ℕ} (ij : i < j) (j4 : j < 4) (h : f i = f j) : False := by
    have hi := (hf i).2
    have hj := (hf j).2
    rw [← h] at hj
    have mo := Int.ModEq.add_left_cancel' _ (hi.trans hj.symm)
    have d := Int.modEq_iff_dvd.mp mo
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < j - i) d
    obtain ⟨⟨l,hl⟩,m⟩ := odd (f i) (hf i).1
    have h3 : f i = 3 := by omega
    have i0 : i = 0 := by omega
    rw [h3,i0,Int.natCast_zero,add_zero] at hi
    rw [Int.modEq_iff_dvd] at hi
    omega
  have inj : Set.InjOn f ↑(Finset.range 4) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (diff h (Finset.mem_range.mp hj) he).elim
    · exact h
    · exact (diff h (Finset.mem_range.mp hi) he.symm).elim
  simpa using Finset.card_le_card_of_injOn (s := Finset.range 4) (t := S) f
    (fun i _ => (hf i).1) inj

lemma nonsq {p m : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ m) : ¬ Squarefree m :=
  fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa [sq] using hd)

lemma repeated {m : ℕ} (hm : ¬ Squarefree m) : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hm
  push Not at hm
  simpa [sq] using hm

/-- Contracting a repeated prime factor retains every prime of the original modulus. -/
lemma keep_support {S T : Finset ℕ} {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : p ^ 2 ∣ m) (sub : S.erase m ⊆ T) (hm' : m / p ∈ T) :
    (S.biUnion Nat.primeFactors) ⊆ T.biUnion Nat.primeFactors := by
  have md := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have mul := Nat.mul_div_cancel' md
  have pm : p ∣ m / p := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [mul,← sq]
    exact hd
  have nz : m / p ≠ 0 := fun h => hm.ne' (by rw [← mul,h,mul_zero])
  intro r hr
  obtain ⟨n,hn,rn⟩ := Finset.mem_biUnion.mp hr
  by_cases eq : n = m
  · subst n
    obtain ⟨hpr,rd,_⟩ := Nat.mem_primeFactors.mp rn
    refine Finset.mem_biUnion.mpr ⟨_,hm',Nat.mem_primeFactors.mpr ⟨hpr,?_,nz⟩⟩
    rw [← mul] at rd
    rcases hpr.dvd_mul.mp rd with d|d
    · exact d.trans pm
    · exact d
  · exact Finset.mem_biUnion.mpr ⟨n,sub (Finset.mem_erase.mpr ⟨eq,hn⟩),rn⟩


/-- In a minimum cover, contraction must collide with an existing modulus
whenever at least one nonsquarefree modulus would remain. -/
lemma collision {S : Finset ℕ} {a : ℕ → ℤ} {m p : ℕ}
    (odd : ∀ n ∈ S, Odd n ∧ 1 < n)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (five : 5 ≤ (S.biUnion Nat.primeFactors).card)
    (least : ∀ (T : Finset ℕ) (b : ℕ → ℤ),
      (∀ n ∈ T, Odd n ∧ 1 < n) →
      (∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)]) →
      (∃ n ∈ T, ¬ Squarefree n) → 5 ≤ (T.biUnion Nat.primeFactors).card →
      ∑ n ∈ S, n ≤ ∑ n ∈ T, n)
    (ms : m ∈ S) (hp : p.Prime) (hd : p ^ 2 ∣ m)
    (left : ¬ Squarefree (m/p) ∨ ∃ n ∈ S, n ≠ m ∧ ¬ Squarefree n) :
    m / p ∈ S := by
  classical
  by_contra out
  have pos : 0 < m := lt_trans Nat.zero_lt_one (odd m ms).2
  have pd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have md := Nat.mul_div_cancel' pd
  have fy : m / p ∣ m := Nat.div_dvd_of_dvd pd
  have lo : 1 < m / p := by
    have pp : p ∣ m / p := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [md,← sq]
      exact hd
    have nz : m / p ≠ 0 := fun h => pos.ne' (by rw [← md,h,mul_zero])
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pp)
  have od : Odd (m/p) := by
    have h := (odd m ms).1
    rw [← md] at h
    exact (Nat.odd_mul.mp h).2
  let T := insert (m/p) (S.erase m)
  let b := Function.update a (m/p) (a m)
  have sub : S.erase m ⊆ T := Finset.subset_insert _ _
  have ins : m/p ∈ T := Finset.mem_insert_self _ _
  have ht : ∀ n ∈ T, Odd n ∧ 1 < n := by
    intro n nh
    rcases Finset.mem_insert.mp nh with rfl|h
    · exact ⟨od,lo⟩
    · exact odd n (Finset.mem_of_mem_erase h)
  have cover : ∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)] := by
    intro x
    obtain ⟨n,ns,hit⟩ := cov x
    by_cases e : n = m
    · subst n
      refine ⟨m/p,ins,?_⟩
      rw [show b (m/p) = a m from Function.update_self _ _ _]
      exact hit.of_dvd (by exact_mod_cast fy)
    · refine ⟨n, sub (Finset.mem_erase.mpr ⟨e,ns⟩),?_⟩
      have ne : n ≠ m/p := fun h => out (h ▸ ns)
      rw [show b n = a n from Function.update_of_ne ne _ _]
      exact hit
  have repeated' : ∃ n ∈ T, ¬ Squarefree n := by
    rcases left with d|⟨n,ns,ne,h⟩
    · exact ⟨_,ins,d⟩
    · exact ⟨n,sub (Finset.mem_erase.mpr ⟨ne,ns⟩),h⟩
  have su := keep_support hp pos hd sub ins
  have minimal := least T b ht cover repeated' (five.trans (Finset.card_le_card su))
  have lt := Nat.div_lt_self pos hp.one_lt
  have outside : m/p ∉ S.erase m := fun h => out (Finset.mem_of_mem_erase h)
  dsimp only [T] at minimal
  rw [Finset.sum_insert outside] at minimal
  have hsum := S.sum_erase_add (fun n => n) ms
  omega

/-- Once the quotient occurs, erasing m keeps all primes. Minimality gives
a private point for m if some other modulus is nonsquarefree. -/
lemma essential {S : Finset ℕ} {a : ℕ → ℤ} {m p : ℕ}
    (odd : ∀ n ∈ S, Odd n ∧ 1 < n)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (five : 5 ≤ (S.biUnion Nat.primeFactors).card)
    (least : ∀ (T : Finset ℕ) (b : ℕ → ℤ),
      (∀ n ∈ T, Odd n ∧ 1 < n) →
      (∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)]) →
      (∃ n ∈ T, ¬ Squarefree n) → 5 ≤ (T.biUnion Nat.primeFactors).card →
      ∑ n ∈ S, n ≤ ∑ n ∈ T, n)
    (ms : m ∈ S) (hp : p.Prime) (hd : p ^ 2 ∣ m)
    (other : ∃ n ∈ S, n ≠ m ∧ ¬ Squarefree n) :
    m/p ∈ S ∧ ∃ x : ℤ, x ≡ a m [ZMOD (m : ℤ)] ∧
      ∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m := by
  have md := collision odd cov five least ms hp hd (Or.inr other)
  refine ⟨md,?_⟩
  have pos : 0 < m := lt_trans Nat.zero_lt_one (odd m ms).2
  have lt := Nat.div_lt_self pos hp.one_lt
  have sub := keep_support hp pos hd (Finset.Subset.refl (S.erase m))
    (Finset.mem_erase.mpr ⟨lt.ne,md⟩)
  obtain ⟨r,rs,rne,rns⟩ := other
  by_contra no
  have cover : ∀ x : ℤ, ∃ n ∈ S.erase m, x ≡ a n [ZMOD (n : ℤ)] := by
    intro x
    by_contra miss
    have only : ∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m := by
      intro n ns hit
      by_contra ne
      exact miss ⟨n,Finset.mem_erase.mpr ⟨ne,ns⟩,hit⟩
    obtain ⟨n,ns,hit⟩ := cov x
    exact no ⟨x, (only n ns hit) ▸ hit,only⟩
  have minimal := least (S.erase m) a (fun n h => odd n (Finset.mem_of_mem_erase h)) cover
    ⟨r,Finset.mem_erase.mpr ⟨rne,rs⟩,rns⟩ (five.trans (Finset.card_le_card sub))
  have hsum := S.sum_erase_add (fun n => n) ms
  omega


/-- The restrictions hold simultaneously for every prime in a minimum with
at least two nonsquarefree moduli. -/
lemma restrictions {S : Finset ℕ} {a : ℕ → ℤ}
    (odd : ∀ n ∈ S, Odd n ∧ 1 < n)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (five : 5 ≤ (S.biUnion Nat.primeFactors).card)
    (least : ∀ (T : Finset ℕ) (b : ℕ → ℤ),
      (∀ n ∈ T, Odd n ∧ 1 < n) →
      (∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)]) →
      (∃ n ∈ T, ¬ Squarefree n) → 5 ≤ (T.biUnion Nat.primeFactors).card →
      ∑ n ∈ S, n ≤ ∑ n ∈ T, n)
    (many : ∀ m ∈ S, ¬ Squarefree m → ∃ n ∈ S, n ≠ m ∧ ¬ Squarefree n) :
    ∀ (p : ℕ), p.Prime →
      (∀ m ∈ S, p^2 ∣ m → m/p ∈ S) ∧
      (∀ m ∈ S, p^2 ∣ m →
        ∃ x : ℤ, x ≡ a m [ZMOD (m : ℤ)] ∧
          (∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m) ∧
          ∀ e t : ℕ, p^(e+1) ∣ m →
            ∃ n ∈ S, p^(e+1) ∣ n ∧
              a n ≡ a m + (p : ℤ)^e * t [ZMOD (p : ℤ)^(e+1)] ∧
              ∀ d : ℕ, d ∣ n → ¬ p^(e+1) ∣ d → x ≡ a n [ZMOD (d : ℤ)]) ∧
      (∀ e : ℕ, 2 ≤ e → (∃ m ∈ S, p^e ∣ m) → (∀ n ∈ S, ¬ p^(e+1) ∣ n) →
        p ≤ (S.filter fun m => p^e ∣ m).card ∧
        e * (S.filter fun m => p^e ∣ m).card ≤ S.card) := by
  intro p hp
  have tight (m : ℕ) (ms : m ∈ S) (d : p ^ 2 ∣ m) :=
    essential odd cov five least ms hp d (many m ms (nonsq hp d))
  have down : ∀ m ∈ S, p ^ 2 ∣ m → m/p ∈ S := fun m ms d => (tight m ms d).1
  refine ⟨down,?_,?_⟩
  · intro m ms hd
    obtain ⟨x,hx,only⟩ := (tight m ms hd).2
    exact ⟨x,hx,only,fun _ t d =>
      children hp d cov (fun n ns => Nat.zero_lt_one.trans (odd n ns).2) hx only t⟩
  · rintro e he ⟨m,ms,d⟩ top
    refine ⟨?_,layer_count hp (fun n ns => Nat.zero_lt_one.trans (odd n ns).2) top down⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    exact children_count hp d cov (fun n ns => Nat.zero_lt_one.trans (odd n ns).2) (tight m ms ((Nat.pow_dvd_pow p he).trans d)).2


/-- If there is just one nonsquarefree class in the minimum, its quotient by
the repeated prime is squarefree and the other classes already cover. -/
lemma single {S : Finset ℕ} {a : ℕ → ℤ} {m p : ℕ}
    (odd : ∀ n ∈ S, Odd n ∧ 1 < n)
    (cov : ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
    (five : 5 ≤ (S.biUnion Nat.primeFactors).card)
    (least : ∀ (T : Finset ℕ) (b : ℕ → ℤ),
      (∀ n ∈ T, Odd n ∧ 1 < n) →
      (∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)]) →
      (∃ n ∈ T, ¬ Squarefree n) → 5 ≤ (T.biUnion Nat.primeFactors).card →
      ∑ n ∈ S, n ≤ ∑ n ∈ T, n)
    (ms : m ∈ S) (hp : p.Prime) (hd : p ^ 2 ∣ m)
    (single : ∀ n ∈ S, n ≠ m → Squarefree n) :
    Squarefree (m/p) ∧ (∀ q : ℕ, q.Prime → (∃ n ∈ S, q^2 ∣ n) → q = p) ∧
    ∀ x : ℤ, ∃ n ∈ S.erase m, x ≡ a n [ZMOD (n : ℤ)] := by
  have sf : Squarefree (m/p) := by
    by_contra no
    have mem := collision odd cov five least ms hp hd (Or.inl no)
    exact no (single _ mem (Nat.div_lt_self (Nat.zero_lt_one.trans (odd m ms).2) hp.one_lt).ne)
  refine ⟨sf,?_,?_⟩
  · rintro q hq ⟨n,ns,d⟩
    have eq : n = m := by
      by_contra ne
      exact nonsq hq d (single n ns ne)
    subst n
    by_contra ne
    have cop := ((Nat.coprime_primes hq hp).mpr ne).pow_left 2
    have pm := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have md : q ^ 2 ∣ p * (m / p) := by rwa [Nat.mul_div_cancel' pm]
    exact nonsq hq (cop.dvd_of_dvd_mul_left md) sf
  · intro x
    by_contra miss
    have only : ∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m := by
      intro n ns hit
      by_contra ne
      exact miss ⟨n,Finset.mem_erase.mpr ⟨ne,ns⟩,hit⟩
    obtain ⟨n,ns,hit⟩ := cov x
    have low := children_count (e := 1) hp hd cov
      (fun n ns => Nat.zero_lt_one.trans (odd n ns).2) ⟨x,(only n ns hit) ▸ hit,only⟩
    have sub : S.filter (fun r => p ^ (1+1) ∣ r) ⊆ ({m} : Finset ℕ) := by
      intro r hr
      obtain ⟨rs,d⟩ := Finset.mem_filter.mp hr
      apply Finset.mem_singleton.mpr
      by_contra ne
      exact nonsq hp d (single r rs ne)
    have bot := low.trans (Finset.card_le_card sub)
    rw [Finset.card_singleton] at bot
    exact hp.one_lt.not_ge bot


/-- One repeated prime. The sole exceptional class, when present, can be
removed. Otherwise all levels at that prime obey the digit restrictions. -/
def H1 : Prop :=
  ¬ ∃ (S : Finset ℕ) (a : ℕ → ℤ) (r : ℕ),
    4 ≤ S.card ∧
    (∀ n ∈ S, Odd n ∧ 1 < n) ∧
    (∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]) ∧
    5 ≤ (S.biUnion Nat.primeFactors).card ∧
    r.Prime ∧ (∃ m ∈ S, r^2 ∣ m) ∧
    (∀ q : ℕ, q.Prime → (∃ n ∈ S, q^2 ∣ n) → q = r) ∧
    ((∃ m ∈ S, r^2 ∣ m ∧ Squarefree (m/r) ∧ (∀ n ∈ S, n ≠ m → Squarefree n) ∧
        ∀ x : ℤ, ∃ n ∈ S.erase m, x ≡ a n [ZMOD (n : ℤ)]) ∨
     (∀ (p : ℕ), p.Prime →
      (∀ m ∈ S, p^2 ∣ m → m/p ∈ S) ∧
      (∀ m ∈ S, p^2 ∣ m →
        ∃ x : ℤ, x ≡ a m [ZMOD (m : ℤ)] ∧
          (∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m) ∧
          ∀ e t : ℕ, p^(e+1) ∣ m →
            ∃ n ∈ S, p^(e+1) ∣ n ∧
              a n ≡ a m + (p : ℤ)^e * t [ZMOD (p : ℤ)^(e+1)] ∧
              ∀ d : ℕ, d ∣ n → ¬ p^(e+1) ∣ d → x ≡ a n [ZMOD (d : ℤ)]) ∧
      (∀ e : ℕ, 2 ≤ e → (∃ m ∈ S, p^e ∣ m) → (∀ n ∈ S, ¬ p^(e+1) ∣ n) →
        p ≤ (S.filter fun m => p^e ∣ m).card ∧
        e * (S.filter fun m => p^e ∣ m).card ≤ S.card)))

/-- Several repeated primes. The digit and height restrictions hold at
all of them in the very same system. -/
def H2 : Prop :=
  ¬ ∃ (S : Finset ℕ) (a : ℕ → ℤ),
    4 ≤ S.card ∧
    (∀ n ∈ S, Odd n ∧ 1 < n) ∧
    (∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]) ∧
    5 ≤ (S.biUnion Nat.primeFactors).card ∧
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧
      (∃ m ∈ S, r^2 ∣ m) ∧ (∃ n ∈ S, s^2 ∣ n)) ∧
    (∀ (p : ℕ), p.Prime →
      (∀ m ∈ S, p^2 ∣ m → m/p ∈ S) ∧
      (∀ m ∈ S, p^2 ∣ m →
        ∃ x : ℤ, x ≡ a m [ZMOD (m : ℤ)] ∧
          (∀ n ∈ S, x ≡ a n [ZMOD (n : ℤ)] → n = m) ∧
          ∀ e t : ℕ, p^(e+1) ∣ m →
            ∃ n ∈ S, p^(e+1) ∣ n ∧
              a n ≡ a m + (p : ℤ)^e * t [ZMOD (p : ℤ)^(e+1)] ∧
              ∀ d : ℕ, d ∣ n → ¬ p^(e+1) ∣ d → x ≡ a n [ZMOD (d : ℤ)]) ∧
      (∀ e : ℕ, 2 ≤ e → (∃ m ∈ S, p^e ∣ m) → (∀ n ∈ S, ¬ p^(e+1) ∣ n) →
        p ≤ (S.filter fun m => p^e ∣ m).card ∧
        e * (S.filter fun m => p^e ∣ m).card ≤ S.card))

theorem main : H1 → H2 → OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro h1 h2 ⟨k,b,f,_,odd₀,inj,cov₀,⟨i,ns₀⟩,five₀⟩
  let possible := fun N : ℕ => ∃ (S : Finset ℕ) (a : ℕ → ℤ),
      (∑ n ∈ S, n) = N ∧
      (∀ n ∈ S, Odd n ∧ 1 < n) ∧
      (∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]) ∧
      (∃ n ∈ S, ¬ Squarefree n) ∧ 5 ≤ (S.biUnion Nat.primeFactors).card
  have ex : ∃ N, possible N := by
    let S := Finset.univ.image f
    have mem (i : Fin k) : f i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine ⟨_, S, Function.extend f b (fun _ => 0),rfl,?_,?_,⟨f i,mem i,ns₀⟩,?_⟩
    · intro m hm
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      exact odd₀ j
    · intro x
      obtain ⟨j,hj⟩ := cov₀ x
      exact ⟨f j,mem j,by rw [inj.extend_apply]; exact hj⟩
    · apply five₀.trans
      apply Finset.card_le_card
      intro r hr
      obtain ⟨j,_,hd⟩ := Finset.mem_biUnion.mp hr
      exact Finset.mem_biUnion.mpr ⟨_,mem j,hd⟩
  obtain ⟨S,a,sum_eq,odd,cov,ns,five⟩ := Nat.find_spec ex
  have least : ∀ (T : Finset ℕ) (b : ℕ → ℤ),
      (∀ n ∈ T, Odd n ∧ 1 < n) →
      (∀ x : ℤ, ∃ n ∈ T, x ≡ b n [ZMOD (n : ℤ)]) →
      (∃ n ∈ T, ¬ Squarefree n) → 5 ≤ (T.biUnion Nat.primeFactors).card →
      ∑ n ∈ S, n ≤ ∑ n ∈ T, n := by
    intro T c od co nr fi
    rw [sum_eq]
    exact Nat.find_min' ex ⟨T,c,rfl,od,co,nr,fi⟩
  have size := four odd cov
  by_cases many : ∀ m ∈ S, ¬ Squarefree m → ∃ n ∈ S, n ≠ m ∧ ¬ Squarefree n
  · have tight := restrictions odd cov five least many
    obtain ⟨m,ms,hm⟩ := ns
    obtain ⟨p,hp,hd⟩ := repeated hm
    by_cases one : ∀ q : ℕ, q.Prime → (∃ n ∈ S, q^2 ∣ n) → q = p
    · exact h1 ⟨S,a,p,size,odd,cov,five,hp,⟨m,ms,hd⟩,one,Or.inr tight⟩
    · push Not at one
      obtain ⟨q,hq,dq,ne⟩ := one
      exact h2 ⟨S,a,size,odd,cov,five,⟨p,q,hp,hq,ne.symm,⟨m,ms,hd⟩,dq⟩,tight⟩
  · push Not at many
    obtain ⟨m,ms,hm,rest⟩ := many
    obtain ⟨p,hp,hd⟩ := repeated hm
    obtain ⟨sf,one,residual⟩ := single odd cov five least ms hp hd rest
    exact h1 ⟨S,a,p,size,odd,cov,five,hp,⟨m,ms,hd⟩,one,
      Or.inl ⟨m,ms,hd,sf,rest,residual⟩⟩

end OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1_H1_R2
