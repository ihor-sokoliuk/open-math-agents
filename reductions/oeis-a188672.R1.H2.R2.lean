import OMAReductions.R_oeis_a188672_R1

-- Credit: @ihor-sokoliuk
/-!
A hit rn + j = p^a comes from one with coprime width and offset
by multiplying both by a power of p. For two widths r < s with s ≤ n
hit by the same base, the ratio s/r must be a positive power of that
base. This gives a cardinal obstruction to covering a family of widths.
-/

namespace OMA.R_oeis_a188672_R1_H2_R2

open Finset

theorem separated {n r s : ℕ} (hrs : r < s) (hr : r ≤ n) :
    r * (n+1) ≤ s*n := by
  calc
    r * (n+1) = r*n+r := by ring
    _ ≤ r*n+n := Nat.add_le_add_left hr _
    _ = (r+1)*n := by ring
    _ ≤ s*n := Nat.mul_le_mul_right _ hrs

/-- A window of width at most n is disjoint from every other window. -/
theorem unique_window {n r s x : ℕ} (hs : s ≤ n)
    (hr1 : r*n < x) (hr2 : x < r*(n+1)) (hs1 : s*n < x) (hs2 : x < s*(n+1)) :
    r = s := by
  rcases lt_trichotomy r s with h|h|h
  · exact (hs1.not_ge (hr2.le.trans (separated h (h.le.trans hs)))).elim
  · exact h
  · exact (hr1.not_ge (hs2.le.trans (separated h hs))).elim

theorem scale_hit {n r x : ℕ} (hl : r*n < x) (hh : x < r*(n+1)) {c : ℕ} (hc : 0 < c) :
    (r*c)*n < x*c ∧ x*c < (r*c)*(n+1) := by
  rw [mul_right_comm r c n, mul_right_comm r c (n+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_right hl hc,Nat.mul_lt_mul_of_pos_right hh hc⟩

theorem same_base {n r s p a b : ℕ} (hp : p.Prime) (hrs : r < s) (hs : s ≤ n)
    (hr1 : r*n < p^a) (hr2 : p^a < r*(n+1))
    (hs1 : s*n < p^b) (hs2 : p^b < s*(n+1)) :
    a < b ∧ s = r*p^(b-a) := by
  have hlt := hr2.trans_le (separated hrs (hrs.le.trans hs))
  have hab : a < b := by
    by_contra! h
    exact (hlt.trans hs1).not_ge (Nat.pow_le_pow_right hp.pos h)
  have h := scale_hit hr1 hr2 (pow_pos hp.pos (b-a))
  rw [← pow_add, Nat.add_sub_of_le hab.le] at h
  exact ⟨hab,(unique_window hs h.1 h.2 hs1 hs2).symm⟩

theorem dyadic_unique {n R r s p a b : ℕ} (hp : p.Prime) (hR : 2*R ≤ n)
    (hr : r ∈ Ico R (2*R)) (hs : s ∈ Ico R (2*R))
    (hr1 : r*n < p^a) (hr2 : p^a < r*(n+1))
    (hs1 : s*n < p^b) (hs2 : p^b < s*(n+1)) : r = s := by
  have no {x y i j : ℕ} (hx : x ∈ Ico R (2*R)) (hy : y ∈ Ico R (2*R))
      (hx1 : x*n < p^i) (hx2 : p^i < x*(n+1)) (hy1 : y*n < p^j) (hy2 : p^j < y*(n+1))
      (h : x < y) : False := by
    obtain ⟨h1,_⟩ := mem_Ico.mp hx
    obtain ⟨_,h2⟩ := mem_Ico.mp hy
    obtain ⟨hij,he⟩ := same_base hp h (h2.le.trans hR) hx1 hx2 hy1 hy2
    have hpow : 2 ≤ p^(j-i) := hp.two_le.trans (Nat.le_self_pow (by omega) _)
    have hle := Nat.mul_le_mul h1 hpow
    rw [mul_comm R, ← he] at hle
    exact h2.not_ge hle
  exact le_antisymm (le_of_not_gt (no hs hr hs1 hs2 hr1 hr2))
    (le_of_not_gt (no hr hs hr1 hr2 hs1 hs2))

/-- The primitive window for a given base is unique up to width n. -/
theorem primitive_unique {n r s p a b : ℕ} (hp : p.Prime) (hr : r ≤ n) (hs : s ≤ n)
    (hnr : ¬p ∣ r) (hns : ¬p ∣ s)
    (hr1 : r*n < p^a) (hr2 : p^a < r*(n+1))
    (hs1 : s*n < p^b) (hs2 : p^b < s*(n+1)) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · obtain ⟨hab,he⟩ := same_base hp h hs hr1 hr2 hs1 hs2
    exact (hns (he ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b-a ≠ 0)) r)).elim
  · exact h
  · obtain ⟨hba,he⟩ := same_base hp h hr hs1 hs2 hr1 hr2
    exact (hnr (he ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : a-b ≠ 0)) s)).elim

/-- A cover on such a family uses distinct prime bases. -/
theorem matching_bound (n : ℕ) (X B : Finset ℕ)
    (hX : ∀ r ∈ X, ∀ s ∈ X, r < s → s ≤ n ∧
      ∀ p k : ℕ, p.Prime → 0 < k → s ≠ r*p^k)
    (hcover : ∀ r ∈ X, ∃ p ∈ B, p.Prime ∧ ∃ a : ℕ, r*n < p^a ∧ p^a < r*(n+1)) :
    X.card ≤ B.card := by
  choose! f hf hprime hex using hcover
  have no (r s : ℕ) (hr : r ∈ X) (hs : s ∈ X) (hlt : r < s) (he : f r = f s) : False := by
    obtain ⟨a,ha,hb⟩ := hex r hr
    obtain ⟨b,hc,hd⟩ := hex s hs
    obtain ⟨hle,havoid⟩ := hX r hr s hs hlt
    rw [← he] at hc hd
    obtain ⟨hab,hpow⟩ := same_base (hprime _ hr) hlt hle ha hb hc hd
    exact havoid (f r) (b-a) (hprime _ hr) (by omega) hpow
  apply card_le_card_of_injOn f (fun r hr => hf r hr)
  intro r hr s hs he
  exact le_antisymm (le_of_not_gt fun h => no s r hs hr h he.symm)
    (le_of_not_gt fun h => no r s hr hs h he)

/-- Exact decomposition of a hit. The primitive width is prime to p. -/
def H1 : Prop :=
  ∀ n r j p a : ℕ, 0 < n → 0 < j → j < r → p.Prime →
    (p^a = r*n+j ↔ ∃ d t e b : ℕ, 1 < d ∧ 0 < t ∧ t < d ∧ d.Coprime t ∧
      ¬ p ∣ d ∧ 0 < e ∧ p^e = d*n+t ∧ r = d*p^b ∧ j = t*p^b ∧
      r.gcd j = p^b ∧ a = e+b)

/-- Find a family of widths whose eligible primitive bases are too few.
The size and ratio conditions apply to distinct pairs only. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 24, 56} : Finset ℕ) →
    IsPrimePow (2*n+1) → (IsPrimePow (3*n+1) ∨ IsPrimePow (3*n+2)) →
    (IsPrimePow (4*n+1) ∨ IsPrimePow (4*n+3)) →
    ∃ X B : Finset ℕ, B.card < X.card ∧ (∀ r ∈ X, 1 < r) ∧
      (∀ r ∈ X, ∀ s ∈ X, r < s → s ≤ n ∧ ∀ p k : ℕ, p.Prime → 0 < k → s ≠ r*p^k) ∧
      ∀ d t p e b : ℕ, 0 < t → t < d → d.Coprime t → p.Prime → ¬p ∣ d →
        0 < e → p^e = d*n+t → d*p^b ∈ X → p ∈ B

theorem main : H1 → H2 → OMA.R_oeis_a188672_R1.H2 := by
  intro h1 h2 n hn he hA hB hC
  obtain ⟨X,B,hlt,hmin,hX,hs⟩ := h2 n hn he hA hB hC
  by_contra! hall
  apply hlt.not_ge
  apply matching_bound n X B hX
  intro r hr
  obtain ⟨j,hj,hjr,hpow⟩ := hall r (hmin _ hr)
  obtain ⟨p,a,hp,_,ha⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨d,t,e,b,_,ht,htd,hco,hpn,he',heq,hr',_⟩ := (h1 n r j p a hn hj hjr hp).mp ha
  have hb := hs d t p e b ht htd hco hp hpn he' heq (hr' ▸ hr)
  exact ⟨p,hb,hp,a,by omega,by rw [mul_add,mul_one]; omega⟩

end OMA.R_oeis_a188672_R1_H2_R2
