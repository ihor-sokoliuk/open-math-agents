import OMAReductions.R_Erdos779_erdos_779_R1_H3_R1

/-!
# Lower-half interval certificates for the primorials at indices 11 through 26

Credit: @ihor-sokoliuk

The proof uses Mathlib's Lucas primality theorem. Each certificate records
a candidate, a base, a bit length, and all prime factors of candidate minus
one with repetitions. For clarity pN denotes a prime fact, iN a zero-based
prime index, and mN the product of the first N primes. All modular checks
run in the kernel. No primality assumption is imported from the search.
-/

open Finset Nat

namespace PrimeIntervals

/-- A kernel-computable form of the Lucas criterion. The list gives the
complete factorization with multiplicity. The fuel b only needs to dominate
the bit length of p - 1. The local recursion performs one squaring per bit. -/
lemma certify (p a b : ℕ) (L : List ℕ) (hp : 1 < p) (hb : p - 1 < 2 ^ b)
    (prod : L.prod = p - 1) (primes : ∀ q ∈ L, Nat.Prime q) :
    let u := Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 1)
      (fun _ f k ↦ (f (k / 2) ^ 2 * a ^ (k % 2)) % p)
    u b (p - 1) = 1 →
    (L.all fun q ↦ (u b ((p - 1) / q)) % p != 1) = true →
    p.Prime := by
  intro u ha hd
  have eval (k e : ℕ) (he : e < 2 ^ k) : (a : ZMod p) ^ e = (u k e : ZMod p) := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using he
      subst e
      change (a : ZMod p) ^ 0 = ((1 : ℕ) : ZMod p)
      simp
    | succ k ih =>
      have h : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      change (a : ZMod p) ^ e = (((u k (e / 2) ^ 2 * a ^ (e % 2)) % p : ℕ) : ZMod p)
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← ih _ h,
        ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]
  apply lucas_primality p (a : ZMod p)
  · rw [eval _ _ hb, ha, Nat.cast_one]
  intro q hq hdiv hbad
  rw [← prod] at hdiv
  have hmem : q ∈ L := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr ↦ (primes r hr).prime) hdiv
  have hne := List.all_eq_true.mp hd q hmem
  rw [eval b _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)] at hbad
  have hv := congrArg ZMod.val hbad
  let : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  simp [hv] at hne

lemma listed {q : ℕ} {L : List ℕ} (h : q.Prime) (t : ∀ p ∈ L, Nat.Prime p) :
    ∀ p ∈ q :: L, Nat.Prime p := List.forall_mem_cons.mpr ⟨h, t⟩

lemma doneList : ∀ p ∈ ([] : List ℕ), Nat.Prime p := by simp

lemma index {p i : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

lemma extend {n P p : ℕ}
    (h : (∏ j ∈ range n, nth Nat.Prime j) = P) (hp : nth Nat.Prime n = p) :
    (∏ j ∈ range (n + 1), nth Nat.Prime j) = P * p := by
  rw [prod_range_succ, h, hp]

/-- Verify a row from the primorial, the next prime, and the two
primality witnesses. Products and endpoint checks are literal arithmetic. -/
lemma interval {n P p q : ℕ} (r : ℕ)
    (h : (∏ j ∈ range (n + 1), nth Nat.Prime j) = P) (hp : nth Nat.Prime (n + 1) = p)
    (hq : Nat.Prime q) (hr : r.Prime) (he : P + r = q) (hlo : p ≤ r) (hhi : 2 * r < p ^ 2) :
    let N := ∏ j ∈ range (n + 1), nth Nat.Prime j
    let y := nth Nat.Prime (n + 1)
    ∃ z : ℕ, z.Prime ∧ y ≤ z ∧ 2 * z < y ^ 2 ∧ (N + z).Prime := by
  dsimp only
  rw [h, hp]
  exact ⟨r, hr, hlo, hhi, he.symm ▸ hq⟩


lemma p2 : Nat.Prime 2 := by decide +kernel
lemma p3 : Nat.Prime 3 := by decide +kernel
lemma p5 : Nat.Prime 5 := by decide +kernel
lemma p7 : Nat.Prime 7 := by decide +kernel
lemma p11 : Nat.Prime 11 := by decide +kernel
lemma p13 : Nat.Prime 13 := by decide +kernel
lemma p17 : Nat.Prime 17 := by decide +kernel
lemma p19 : Nat.Prime 19 := by decide +kernel
lemma p23 : Nat.Prime 23 := by decide +kernel
lemma p29 : Nat.Prime 29 := by decide +kernel
lemma p31 : Nat.Prime 31 := by decide +kernel
lemma p37 : Nat.Prime 37 := by decide +kernel
lemma p41 : Nat.Prime 41 := by decide +kernel
lemma p43 : Nat.Prime 43 := by decide +kernel
lemma p47 : Nat.Prime 47 := by decide +kernel
lemma p53 : Nat.Prime 53 := by decide +kernel
lemma p59 : Nat.Prime 59 := by decide +kernel
lemma p61 : Nat.Prime 61 := by decide +kernel
lemma p67 : Nat.Prime 67 := by decide +kernel
lemma p71 : Nat.Prime 71 := by decide +kernel
lemma p79 : Nat.Prime 79 := by decide +kernel
lemma p83 : Nat.Prime 83 := by decide +kernel
lemma p89 : Nat.Prime 89 := by decide +kernel
lemma p97 : Nat.Prime 97 := by decide +kernel
lemma p103 : Nat.Prime 103 := by decide +kernel
lemma p107 : Nat.Prime 107 := by decide +kernel
lemma p109 : Nat.Prime 109 := by decide +kernel
lemma p113 : Nat.Prime 113 := by decide +kernel
lemma p131 : Nat.Prime 131 := by decide +kernel
lemma p137 : Nat.Prime 137 := by decide +kernel
lemma p139 : Nat.Prime 139 := by decide +kernel
lemma p151 : Nat.Prime 151 := by decide +kernel
lemma p163 : Nat.Prime 163 := by decide +kernel
lemma p167 : Nat.Prime 167 := by decide +kernel
lemma p179 : Nat.Prime 179 := by decide +kernel
lemma p181 : Nat.Prime 181 := by decide +kernel
lemma p233 : Nat.Prime 233 := by decide +kernel
lemma p239 : Nat.Prime 239 := by decide +kernel
lemma p241 : Nat.Prime 241 := by decide +kernel
lemma p257 : Nat.Prime 257 := by decide +kernel
lemma p277 : Nat.Prime 277 := by decide +kernel
lemma p281 : Nat.Prime 281 := by decide +kernel
lemma p293 : Nat.Prime 293 := by decide +kernel
lemma p311 : Nat.Prime 311 := by decide +kernel
lemma p313 : Nat.Prime 313 := by decide +kernel
lemma p317 : Nat.Prime 317 := by decide +kernel
lemma p331 : Nat.Prime 331 := by decide +kernel
lemma p337 : Nat.Prime 337 := by decide +kernel
lemma p349 : Nat.Prime 349 := by decide +kernel
lemma p359 : Nat.Prime 359 := by decide +kernel
lemma p383 : Nat.Prime 383 := by decide +kernel
lemma p397 : Nat.Prime 397 := by decide +kernel
lemma p401 : Nat.Prime 401 := by decide +kernel
lemma p409 : Nat.Prime 409 := by decide +kernel
lemma p443 : Nat.Prime 443 := by decide +kernel
lemma p457 : Nat.Prime 457 := by decide +kernel
lemma p461 : Nat.Prime 461 := by decide +kernel
lemma p479 : Nat.Prime 479 := by decide +kernel
lemma p499 : Nat.Prime 499 := by decide +kernel
lemma p509 : Nat.Prime 509 := by decide +kernel
lemma p547 : Nat.Prime 547 := by decide +kernel
lemma p571 : Nat.Prime 571 := by decide +kernel
lemma p599 : Nat.Prime 599 := by decide +kernel
lemma p659 : Nat.Prime 659 := by decide +kernel
lemma p661 : Nat.Prime 661 := by decide +kernel
lemma p701 : Nat.Prime 701 := by decide +kernel
lemma p733 : Nat.Prime 733 := by decide +kernel
lemma p739 : Nat.Prime 739 := by decide +kernel
lemma p743 : Nat.Prime 743 := by decide +kernel
lemma p751 : Nat.Prime 751 := by decide +kernel
lemma p757 : Nat.Prime 757 := by decide +kernel
lemma p769 : Nat.Prime 769 := by decide +kernel
lemma p787 : Nat.Prime 787 := by decide +kernel
lemma p859 : Nat.Prime 859 := by decide +kernel

lemma p1019 : Nat.Prime 1019 :=
  certify 1019 2 10 [2, 509]
    (by decide) (by decide) rfl
    (listed p2 (listed p509 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p1093 : Nat.Prime 1093 :=
  certify 1093 5 11 [2, 2, 3, 7, 13]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p7 (listed p13 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p1201 : Nat.Prime 1201 :=
  certify 1201 11 11 [2, 2, 2, 2, 3, 5, 5]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p5 (listed p5 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p1543 : Nat.Prime 1543 :=
  certify 1543 5 11 [2, 3, 257]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p257 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p1583 : Nat.Prime 1583 :=
  certify 1583 5 11 [2, 7, 113]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p113 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p1597 : Nat.Prime 1597 :=
  certify 1597 11 11 [2, 2, 3, 7, 19]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p7 (listed p19 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p1723 : Nat.Prime 1723 :=
  certify 1723 3 11 [2, 3, 7, 41]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p7 (listed p41 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p1847 : Nat.Prime 1847 :=
  certify 1847 5 11 [2, 13, 71]
    (by decide) (by decide) rfl
    (listed p2 (listed p13 (listed p71 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p1973 : Nat.Prime 1973 :=
  certify 1973 2 11 [2, 2, 17, 29]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p17 (listed p29 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p2039 : Nat.Prime 2039 :=
  certify 2039 7 11 [2, 1019]
    (by decide) (by decide) rfl
    (listed p2 (listed p1019 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p2339 : Nat.Prime 2339 :=
  certify 2339 2 12 [2, 7, 167]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p167 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p2371 : Nat.Prime 2371 :=
  certify 2371 2 12 [2, 3, 5, 79]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p5 (listed p79 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p2417 : Nat.Prime 2417 :=
  certify 2417 3 12 [2, 2, 2, 2, 151]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p151 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p2609 : Nat.Prime 2609 :=
  certify 2609 3 12 [2, 2, 2, 2, 163]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p163 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p2657 : Nat.Prime 2657 :=
  certify 2657 3 12 [2, 2, 2, 2, 2, 83]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p2 (listed p83 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p3167 : Nat.Prime 3167 :=
  certify 3167 5 12 [2, 1583]
    (by decide) (by decide) rfl
    (listed p2 (listed p1583 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p3373 : Nat.Prime 3373 :=
  certify 3373 5 12 [2, 2, 3, 281]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p281 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p3947 : Nat.Prime 3947 :=
  certify 3947 2 12 [2, 1973]
    (by decide) (by decide) rfl
    (listed p2 (listed p1973 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p4441 : Nat.Prime 4441 :=
  certify 4441 21 13 [2, 2, 2, 3, 5, 37]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p3 (listed p5 (listed p37 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p4679 : Nat.Prime 4679 :=
  certify 4679 11 13 [2, 2339]
    (by decide) (by decide) rfl
    (listed p2 (listed p2339 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p4793 : Nat.Prime 4793 :=
  certify 4793 3 13 [2, 2, 2, 599]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p599 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p4903 : Nat.Prime 4903 :=
  certify 4903 3 13 [2, 3, 19, 43]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p19 (listed p43 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p5209 : Nat.Prime 5209 :=
  certify 5209 17 13 [2, 2, 2, 3, 7, 31]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p3 (listed p7 (listed p31 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p5233 : Nat.Prime 5233 :=
  certify 5233 10 13 [2, 2, 2, 2, 3, 109]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p109 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p5273 : Nat.Prime 5273 :=
  certify 5273 3 13 [2, 2, 2, 659]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p659 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p5581 : Nat.Prime 5581 :=
  certify 5581 6 13 [2, 2, 3, 3, 5, 31]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p3 (listed p5 (listed p31 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p7547 : Nat.Prime 7547 :=
  certify 7547 2 13 [2, 7, 7, 7, 11]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p7 (listed p7 (listed p11 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p8243 : Nat.Prime 8243 :=
  certify 8243 2 14 [2, 13, 317]
    (by decide) (by decide) rfl
    (listed p2 (listed p13 (listed p317 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p8389 : Nat.Prime 8389 :=
  certify 8389 6 14 [2, 2, 3, 3, 233]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p3 (listed p233 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p8999 : Nat.Prime 8999 :=
  certify 8999 7 14 [2, 11, 409]
    (by decide) (by decide) rfl
    (listed p2 (listed p11 (listed p409 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p9587 : Nat.Prime 9587 :=
  certify 9587 2 14 [2, 4793]
    (by decide) (by decide) rfl
    (listed p2 (listed p4793 doneList))
    (by decide +kernel) (by decide +kernel)

lemma p12011 : Nat.Prime 12011 :=
  certify 12011 2 14 [2, 5, 1201]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p1201 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p12451 : Nat.Prime 12451 :=
  certify 12451 3 14 [2, 3, 5, 5, 83]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p5 (listed p5 (listed p83 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p14537 : Nat.Prime 14537 :=
  certify 14537 3 14 [2, 2, 2, 23, 79]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p23 (listed p79 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p17539 : Nat.Prime 17539 :=
  certify 17539 3 15 [2, 3, 37, 79]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p37 (listed p79 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p29207 : Nat.Prime 29207 :=
  certify 29207 5 15 [2, 17, 859]
    (by decide) (by decide) rfl
    (listed p2 (listed p17 (listed p859 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p31147 : Nat.Prime 31147 :=
  certify 31147 2 15 [2, 3, 29, 179]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p29 (listed p179 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p31543 : Nat.Prime 31543 :=
  certify 31543 3 15 [2, 3, 7, 751]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p7 (listed p751 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p34439 : Nat.Prime 34439 :=
  certify 34439 11 16 [2, 67, 257]
    (by decide) (by decide) rfl
    (listed p2 (listed p67 (listed p257 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p35323 : Nat.Prime 35323 :=
  certify 35323 3 16 [2, 3, 7, 29, 29]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p7 (listed p29 (listed p29 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p42437 : Nat.Prime 42437 :=
  certify 42437 2 16 [2, 2, 103, 103]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p103 (listed p103 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p42589 : Nat.Prime 42589 :=
  certify 42589 2 16 [2, 2, 3, 3, 7, 13, 13]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p3 (listed p7 (listed p13 (listed p13 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p110821 : Nat.Prime 110821 :=
  certify 110821 2 17 [2, 2, 3, 5, 1847]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p5 (listed p1847 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p166703 : Nat.Prime 166703 :=
  certify 166703 5 18 [2, 17, 4903]
    (by decide) (by decide) rfl
    (listed p2 (listed p17 (listed p4903 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p205553 : Nat.Prime 205553 :=
  certify 205553 3 18 [2, 2, 2, 2, 29, 443]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p29 (listed p443 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p391351 : Nat.Prime 391351 :=
  certify 391351 7 19 [2, 3, 5, 5, 2609]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p5 (listed p5 (listed p2609 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p423859 : Nat.Prime 423859 :=
  certify 423859 10 19 [2, 3, 41, 1723]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p41 (listed p1723 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p974891 : Nat.Prime 974891 :=
  certify 974891 2 20 [2, 5, 7, 19, 733]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p7 (listed p19 (listed p733 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p1668929 : Nat.Prime 1668929 :=
  certify 1668929 3 21 [2, 2, 2, 2, 2, 2, 89, 293]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p2 (listed p2 (listed p89 (listed p293 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p1673953 : Nat.Prime 1673953 :=
  certify 1673953 5 21 [2, 2, 2, 2, 2, 3, 7, 47, 53]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p7 (listed p47 (listed p53 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p2486611 : Nat.Prime 2486611 :=
  certify 2486611 2 22 [2, 3, 3, 5, 7, 3947]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p5 (listed p7 (listed p3947 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p2978419 : Nat.Prime 2978419 :=
  certify 2978419 2 22 [2, 3, 31, 67, 239]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p31 (listed p67 (listed p239 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p6536377 : Nat.Prime 6536377 :=
  certify 6536377 5 23 [2, 2, 2, 3, 3, 3, 3, 7, 11, 131]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p3 (listed p3 (listed p3 (listed p3 (listed p7 (listed p11 (listed p131 doneList))))))))))
    (by decide +kernel) (by decide +kernel)

lemma p6964651 : Nat.Prime 6964651 :=
  certify 6964651 2 23 [2, 3, 3, 3, 5, 5, 7, 11, 67]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p3 (listed p5 (listed p5 (listed p7 (listed p11 (listed p67 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p11913677 : Nat.Prime 11913677 :=
  certify 11913677 2 24 [2, 2, 2978419]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2978419 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p13963447 : Nat.Prime 13963447 :=
  certify 13963447 7 24 [2, 3, 3, 7, 110821]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p7 (listed p110821 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p244062487 : Nat.Prime 244062487 :=
  certify 244062487 3 28 [2, 3, 3, 19, 137, 5209]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p19 (listed p137 (listed p5209 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p261455081 : Nat.Prime 261455081 :=
  certify 261455081 3 28 [2, 2, 2, 5, 6536377]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p5 (listed p6536377 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p765729301 : Nat.Prime 765729301 :=
  certify 765729301 6 30 [2, 2, 3, 5, 5, 7, 17, 89, 241]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p5 (listed p5 (listed p7 (listed p17 (listed p89 (listed p241 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p1833386749 : Nat.Prime 1833386749 :=
  certify 1833386749 2 31 [2, 2, 3, 31, 281, 17539]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p31 (listed p281 (listed p17539 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p3586899851 : Nat.Prime 3586899851 :=
  certify 3586899851 2 32 [2, 5, 5, 349, 205553]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p5 (listed p349 (listed p205553 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p321354769259 : Nat.Prime 321354769259 :=
  certify 321354769259 2 39 [2, 37, 311, 13963447]
    (by decide) (by decide) rfl
    (listed p2 (listed p37 (listed p311 (listed p13963447 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p375378796561 : Nat.Prime 375378796561 :=
  certify 375378796561 7 39 [2, 2, 2, 2, 3, 5, 17, 37, 2486611]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p5 (listed p17 (listed p37 (listed p2486611 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p409741649927 : Nat.Prime 409741649927 :=
  certify 409741649927 5 39 [2, 7, 547, 5581, 9587]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p547 (listed p5581 (listed p9587 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p7420738135387 : Nat.Prime 7420738135387 :=
  certify 7420738135387 2 43 [2, 3, 311, 571, 6964651]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p311 (listed p571 (listed p6964651 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p8833860739373 : Nat.Prime 8833860739373 :=
  certify 8833860739373 2 44 [2, 2, 37, 53, 2657, 423859]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p37 (listed p53 (listed p2657 (listed p423859 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p35417365217183 : Nat.Prime 35417365217183 :=
  certify 35417365217183 5 46 [2, 13, 743, 1833386749]
    (by decide) (by decide) rfl
    (listed p2 (listed p13 (listed p743 (listed p1833386749 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p46710548091679 : Nat.Prime 46710548091679 :=
  certify 46710548091679 3 46 [2, 3, 19, 409741649927]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p19 (listed p409741649927 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p67436914080779 : Nat.Prime 67436914080779 :=
  certify 67436914080779 2 46 [2, 11, 41, 59, 757, 1673953]
    (by decide) (by decide) rfl
    (listed p2 (listed p11 (listed p41 (listed p59 (listed p757 (listed p1673953 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p99254104058141 : Nat.Prime 99254104058141 :=
  certify 99254104058141 2 47 [2, 2, 5, 359, 35323, 391351]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p5 (listed p359 (listed p35323 (listed p391351 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p168152490784171 : Nat.Prime 168152490784171 :=
  certify 168152490784171 2 48 [2, 3, 3, 5, 701, 1597, 1668929]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p5 (listed p701 (listed p1597 (listed p1668929 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p304250263527823 : Nat.Prime 304250263527823 :=
  certify 304250263527823 5 49 [2, 3, 17, 97, 31543, 974891]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p17 (listed p97 (listed p31543 (listed p974891 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p1253458014037123 : Nat.Prime 1253458014037123 :=
  certify 1253458014037123 2 51 [2, 3, 337, 2371, 261455081]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p337 (listed p2371 (listed p261455081 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p5028604029511537 : Nat.Prime 5028604029511537 :=
  certify 5028604029511537 5 53 [2, 2, 2, 2, 3, 29207, 3586899851]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p29207 (listed p3586899851 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p13082761331671127 : Nat.Prime 13082761331671127 :=
  certify 13082761331671127 5 54 [2, 97, 67436914080779]
    (by decide) (by decide) rfl
    (listed p2 (listed p97 (listed p67436914080779 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p26811854604623747 : Nat.Prime 26811854604623747 :=
  certify 26811854604623747 5 55 [2, 7, 41, 46710548091679]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p41 (listed p46710548091679 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p171343115340920407 : Nat.Prime 171343115340920407 :=
  certify 171343115340920407 5 58 [2, 3, 3, 3, 3, 3, 13, 107, 331, 765729301]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p3 (listed p3 (listed p3 (listed p13 (listed p107 (listed p331 (listed p765729301 doneList))))))))))
    (by decide +kernel) (by decide +kernel)

lemma p614889782588492639 : Nat.Prime 614889782588492639 :=
  certify 614889782588492639 7 60 [2, 61, 383, 457, 2417, 11913677]
    (by decide) (by decide) rfl
    (listed p2 (listed p61 (listed p383 (listed p457 (listed p2417 (listed p11913677 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p881963228638291067 : Nat.Prime 881963228638291067 :=
  certify 881963228638291067 2 60 [2, 12451, 35417365217183]
    (by decide) (by decide) rfl
    (listed p2 (listed p12451 (listed p35417365217183 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p1854050691979605241 : Nat.Prime 1854050691979605241 :=
  certify 1854050691979605241 21 61 [2, 2, 2, 3, 3, 5, 11, 53, 8833860739373]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p3 (listed p3 (listed p5 (listed p11 (listed p53 (listed p8833860739373 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p32589158477190045791 : Nat.Prime 32589158477190045791 :=
  certify 32589158477190045791 11 65 [2, 5, 53, 113, 661, 3373, 244062487]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p53 (listed p113 (listed p661 (listed p3373 (listed p244062487 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p49389940803744299753 : Nat.Prime 49389940803744299753 :=
  certify 49389940803744299753 3 66 [2, 2, 2, 7, 881963228638291067]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p7 (listed p881963228638291067 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p1750280929459874409901 : Nat.Prime 1750280929459874409901 :=
  certify 1750280929459874409901 2 71 [2, 2, 3, 5, 5, 499, 31147, 375378796561]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p5 (listed p5 (listed p499 (listed p31147 (listed p375378796561 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p1922760350154212639269 : Nat.Prime 1922760350154212639269 :=
  certify 1922760350154212639269 6 71 [2, 2, 3, 11, 11, 139, 757, 8389, 8999, 166703]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p11 (listed p11 (listed p139 (listed p757 (listed p8389 (listed p8999 (listed p166703 doneList))))))))))
    (by decide +kernel) (by decide +kernel)

lemma p117288381359406970984451 : Nat.Prime 117288381359406970984451 :=
  certify 117288381359406970984451 6 77 [2, 5, 5, 59, 181, 443, 1543, 321354769259]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p5 (listed p59 (listed p181 (listed p443 (listed p1543 (listed p321354769259 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p665089408251730378701523 : Nat.Prime 665089408251730378701523 :=
  certify 665089408251730378701523 2 80 [2, 3, 3, 107, 461, 7547, 99254104058141]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p107 (listed p461 (listed p7547 (listed p99254104058141 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p7858321551080267055879917 : Nat.Prime 7858321551080267055879917 :=
  certify 7858321551080267055879917 2 83 [2, 2, 7, 7, 59, 337, 401, 5028604029511537]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p7 (listed p7 (listed p59 (listed p337 (listed p401 (listed p5028604029511537 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p12273499069612065977220007 : Nat.Prime 12273499069612065977220007 :=
  certify 12273499069612065977220007 13 84 [2, 3, 83, 499, 49389940803744299753]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p83 (listed p499 (listed p49389940803744299753 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p557940830126698960967416277 : Nat.Prime 557940830126698960967416277 :=
  certify 557940830126698960967416277 2 89 [2, 2, 113, 3167, 14537, 26811854604623747]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p113 (listed p3167 (listed p14537 (listed p26811854604623747 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p1543549830155963896206871027 : Nat.Prime 1543549830155963896206871027 :=
  certify 1543549830155963896206871027 2 91 [2, 3, 3, 17, 79, 34439, 1854050691979605241]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p3 (listed p17 (listed p79 (listed p34439 (listed p1854050691979605241 doneList)))))))
    (by decide +kernel) (by decide +kernel)

lemma p2641744472365084489243911787 : Nat.Prime 2641744472365084489243911787 :=
  certify 2641744472365084489243911787 2 92 [2, 3, 239, 2039, 5273, 171343115340920407]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p239 (listed p2039 (listed p5273 (listed p171343115340920407 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p24895626729678771535555408937 : Nat.Prime 24895626729678771535555408937 :=
  certify 24895626729678771535555408937 3 95 [2, 2, 2, 4679, 665089408251730378701523]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p4679 (listed p665089408251730378701523 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p40729680599249024150621323783 : Nat.Prime 40729680599249024150621323783 :=
  certify 40729680599249024150621323783 5 96 [2, 3, 13, 79, 313, 397, 42437, 1253458014037123]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p13 (listed p79 (listed p313 (listed p397 (listed p42437 (listed p1253458014037123 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p149373760378072629213332453623 : Nat.Prime 149373760378072629213332453623 :=
  certify 149373760378072629213332453623 3 97 [2, 3, 24895626729678771535555408937]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p24895626729678771535555408937 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p563427248289611500750261641343 : Nat.Prime 563427248289611500750261641343 :=
  certify 563427248289611500750261641343 10 99 [2, 3, 7, 1093, 12273499069612065977220007]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p7 (listed p1093 (listed p12273499069612065977220007 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p989457243208123835261449404769 : Nat.Prime 989457243208123835261449404769 :=
  certify 989457243208123835261449404769 17 100 [2, 2, 2, 2, 2, 3, 43, 83, 739, 4441, 5233, 168152490784171]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p2 (listed p3 (listed p43 (listed p83 (listed p739 (listed p4441 (listed p5233 (listed p168152490784171 doneList))))))))))))
    (by decide +kernel) (by decide +kernel)

lemma p3217644767340672907899084556567 : Nat.Prime 3217644767340672907899084556567 :=
  certify 3217644767340672907899084556567 5 102 [2, 3, 7, 29, 2641744472365084489243911787]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p7 (listed p29 (listed p2641744472365084489243911787 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p135930121944046092584132532796931 : Nat.Prime 135930121944046092584132532796931 :=
  certify 135930121944046092584132532796931 6 107 [2, 5, 7, 13, 149373760378072629213332453623]
    (by decide) (by decide) rfl
    (listed p2 (listed p5 (listed p7 (listed p13 (listed p149373760378072629213332453623 doneList)))))
    (by decide +kernel) (by decide +kernel)

lemma p267064515689275851355624017996583 : Nat.Prime 267064515689275851355624017996583 :=
  certify 267064515689275851355624017996583 3 108 [2, 3, 79, 563427248289611500750261641343]
    (by decide) (by decide) rfl
    (listed p2 (listed p3 (listed p79 (listed p563427248289611500750261641343 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p3493284793856846098110760829290541 : Nat.Prime 3493284793856846098110760829290541 :=
  certify 3493284793856846098110760829290541 2 112 [2, 2, 5, 11, 277, 769, 42589, 1750280929459874409901]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p5 (listed p11 (listed p277 (listed p769 (listed p42589 (listed p1750280929459874409901 doneList))))))))
    (by decide +kernel) (by decide +kernel)

lemma p23768741896345550770650537601360919 : Nat.Prime 23768741896345550770650537601360919 :=
  certify 23768741896345550770650537601360919 19 115 [2, 12011, 989457243208123835261449404769]
    (by decide) (by decide) rfl
    (listed p2 (listed p12011 (listed p989457243208123835261449404769 doneList)))
    (by decide +kernel) (by decide +kernel)

lemma p121535680771658330323623860584815953 : Nat.Prime 121535680771658330323623860584815953 :=
  certify 121535680771658330323623860584815953 3 117 [2, 2, 2, 2, 13, 13, 37, 787, 1543549830155963896206871027]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p2 (listed p2 (listed p13 (listed p13 (listed p37 (listed p787 (listed p1543549830155963896206871027 doneList)))))))))
    (by decide +kernel) (by decide +kernel)

lemma p2305567963945518424753102147331757061 : Nat.Prime 2305567963945518424753102147331757061 :=
  certify 2305567963945518424753102147331757061 2 121 [2, 2, 3, 5, 11, 3493284793856846098110760829290541]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p3 (listed p5 (listed p11 (listed p3493284793856846098110760829290541 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma p232862364358497360900063316880507365949 : Nat.Prime 232862364358497360900063316880507365949 :=
  certify 232862364358497360900063316880507365949 2 128 [2, 2, 479, 121535680771658330323623860584815953]
    (by decide) (by decide) rfl
    (listed p2 (listed p2 (listed p479 (listed p121535680771658330323623860584815953 doneList))))
    (by decide +kernel) (by decide +kernel)

lemma p23984823528925228172706521638692258399599 : Nat.Prime 23984823528925228172706521638692258399599 :=
  certify 23984823528925228172706521638692258399599 14 135 [2, 7, 11, 139, 8243, 135930121944046092584132532796931]
    (by decide) (by decide) rfl
    (listed p2 (listed p7 (listed p11 (listed p139 (listed p8243 (listed p135930121944046092584132532796931 doneList))))))
    (by decide +kernel) (by decide +kernel)

lemma i0 : nth Nat.Prime 0 = 2 := index (by decide +kernel) (by decide +kernel)
lemma i1 : nth Nat.Prime 1 = 3 := index (by decide +kernel) (by decide +kernel)
lemma i2 : nth Nat.Prime 2 = 5 := index (by decide +kernel) (by decide +kernel)
lemma i3 : nth Nat.Prime 3 = 7 := index (by decide +kernel) (by decide +kernel)
lemma i4 : nth Nat.Prime 4 = 11 := index (by decide +kernel) (by decide +kernel)
lemma i5 : nth Nat.Prime 5 = 13 := index (by decide +kernel) (by decide +kernel)
lemma i6 : nth Nat.Prime 6 = 17 := index (by decide +kernel) (by decide +kernel)
lemma i7 : nth Nat.Prime 7 = 19 := index (by decide +kernel) (by decide +kernel)
lemma i8 : nth Nat.Prime 8 = 23 := index (by decide +kernel) (by decide +kernel)
lemma i9 : nth Nat.Prime 9 = 29 := index (by decide +kernel) (by decide +kernel)
lemma i10 : nth Nat.Prime 10 = 31 := index (by decide +kernel) (by decide +kernel)
lemma i11 : nth Nat.Prime 11 = 37 := index (by decide +kernel) (by decide +kernel)
lemma i12 : nth Nat.Prime 12 = 41 := index (by decide +kernel) (by decide +kernel)
lemma i13 : nth Nat.Prime 13 = 43 := index (by decide +kernel) (by decide +kernel)
lemma i14 : nth Nat.Prime 14 = 47 := index (by decide +kernel) (by decide +kernel)
lemma i15 : nth Nat.Prime 15 = 53 := index (by decide +kernel) (by decide +kernel)
lemma i16 : nth Nat.Prime 16 = 59 := index (by decide +kernel) (by decide +kernel)
lemma i17 : nth Nat.Prime 17 = 61 := index (by decide +kernel) (by decide +kernel)
lemma i18 : nth Nat.Prime 18 = 67 := index (by decide +kernel) (by decide +kernel)
lemma i19 : nth Nat.Prime 19 = 71 := index (by decide +kernel) (by decide +kernel)
lemma i20 : nth Nat.Prime 20 = 73 := index (by decide +kernel) (by decide +kernel)
lemma i21 : nth Nat.Prime 21 = 79 := index (by decide +kernel) (by decide +kernel)
lemma i22 : nth Nat.Prime 22 = 83 := index (by decide +kernel) (by decide +kernel)
lemma i23 : nth Nat.Prime 23 = 89 := index (by decide +kernel) (by decide +kernel)
lemma i24 : nth Nat.Prime 24 = 97 := index (by decide +kernel) (by decide +kernel)
lemma i25 : nth Nat.Prime 25 = 101 := index (by decide +kernel) (by decide +kernel)
lemma i26 : nth Nat.Prime 26 = 103 := index (by decide +kernel) (by decide +kernel)
lemma i27 : nth Nat.Prime 27 = 107 := index (by decide +kernel) (by decide +kernel)

lemma m0 : (∏ j ∈ range 0, nth Nat.Prime j) = 1 := by simp
lemma m1 : (∏ j ∈ range 1, nth Nat.Prime j) = 2 := extend m0 i0
lemma m2 : (∏ j ∈ range 2, nth Nat.Prime j) = 6 := extend m1 i1
lemma m3 : (∏ j ∈ range 3, nth Nat.Prime j) = 30 := extend m2 i2
lemma m4 : (∏ j ∈ range 4, nth Nat.Prime j) = 210 := extend m3 i3
lemma m5 : (∏ j ∈ range 5, nth Nat.Prime j) = 2310 := extend m4 i4
lemma m6 : (∏ j ∈ range 6, nth Nat.Prime j) = 30030 := extend m5 i5
lemma m7 : (∏ j ∈ range 7, nth Nat.Prime j) = 510510 := extend m6 i6
lemma m8 : (∏ j ∈ range 8, nth Nat.Prime j) = 9699690 := extend m7 i7
lemma m9 : (∏ j ∈ range 9, nth Nat.Prime j) = 223092870 := extend m8 i8
lemma m10 : (∏ j ∈ range 10, nth Nat.Prime j) = 6469693230 := extend m9 i9
lemma m11 : (∏ j ∈ range 11, nth Nat.Prime j) = 200560490130 := extend m10 i10
lemma m12 : (∏ j ∈ range 12, nth Nat.Prime j) = 7420738134810 := extend m11 i11
lemma m13 : (∏ j ∈ range 13, nth Nat.Prime j) = 304250263527210 := extend m12 i12
lemma m14 : (∏ j ∈ range 14, nth Nat.Prime j) = 13082761331670030 := extend m13 i13
lemma m15 : (∏ j ∈ range 15, nth Nat.Prime j) = 614889782588491410 := extend m14 i14
lemma m16 : (∏ j ∈ range 16, nth Nat.Prime j) = 32589158477190044730 := extend m15 i15
lemma m17 : (∏ j ∈ range 17, nth Nat.Prime j) = 1922760350154212639070 := extend m16 i16
lemma m18 : (∏ j ∈ range 18, nth Nat.Prime j) = 117288381359406970983270 := extend m17 i17
lemma m19 : (∏ j ∈ range 19, nth Nat.Prime j) = 7858321551080267055879090 := extend m18 i18
lemma m20 : (∏ j ∈ range 20, nth Nat.Prime j) = 557940830126698960967415390 := extend m19 i19
lemma m21 : (∏ j ∈ range 21, nth Nat.Prime j) = 40729680599249024150621323470 := extend m20 i20
lemma m22 : (∏ j ∈ range 22, nth Nat.Prime j) = 3217644767340672907899084554130 := extend m21 i21
lemma m23 : (∏ j ∈ range 23, nth Nat.Prime j) = 267064515689275851355624017992790 := extend m22 i22
lemma m24 : (∏ j ∈ range 24, nth Nat.Prime j) = 23768741896345550770650537601358310 := extend m23 i23
lemma m25 : (∏ j ∈ range 25, nth Nat.Prime j) = 2305567963945518424753102147331756070 := extend m24 i24
lemma m26 : (∏ j ∈ range 26, nth Nat.Prime j) = 232862364358497360900063316880507363070 := extend m25 i25
lemma m27 : (∏ j ∈ range 27, nth Nat.Prime j) = 23984823528925228172706521638692258396210 := extend m26 i26

end PrimeIntervals

open PrimeIntervals in
theorem OMA.solution : OMA.R_Erdos779_erdos_779_R1_H3_R1.H2 := by
  intro n hn hN
  interval_cases n
  · exact interval 577 m12 i12 p7420738135387 (by norm_num) rfl (by decide) (by decide)
  · exact interval 613 m13 i13 p304250263527823 (by norm_num) rfl (by decide) (by decide)
  · exact interval 1097 m14 i14 p13082761331671127 (by norm_num) rfl (by decide) (by decide)
  · exact interval 1229 m15 i15 p614889782588492639 (by norm_num) rfl (by decide) (by decide)
  · exact interval 1061 m16 i16 p32589158477190045791 (by norm_num) rfl (by decide) (by decide)
  · exact interval 199 m17 i17 p1922760350154212639269 (by norm_num) rfl (by decide) (by decide)
  · exact interval 1181 m18 i18 p117288381359406970984451 (by norm_num) rfl (by decide) (by decide)
  · exact interval 827 m19 i19 p7858321551080267055879917 (by norm_num) rfl (by decide) (by decide)
  · exact interval 887 m20 i20 p557940830126698960967416277 (by norm_num) rfl (by decide) (by decide)
  · exact interval 313 m21 i21 p40729680599249024150621323783 (by norm_num) rfl (by decide) (by decide)
  · exact interval 2437 m22 i22 p3217644767340672907899084556567 (by norm_num) rfl (by decide) (by decide)
  · exact interval 3793 m23 i23 p267064515689275851355624017996583 (by norm_num) rfl (by decide) (by decide)
  · exact interval 2609 m24 i24 p23768741896345550770650537601360919 (by norm_num) rfl (by decide) (by decide)
  · exact interval 991 m25 i25 p2305567963945518424753102147331757061 (by norm_num) rfl (by decide) (by decide)
  · exact interval 2879 m26 i26 p232862364358497360900063316880507365949 (by norm_num) rfl (by decide) (by decide)
  · exact interval 3389 m27 i27 p23984823528925228172706521638692258399599 (by norm_num) rfl (by decide) (by decide)
