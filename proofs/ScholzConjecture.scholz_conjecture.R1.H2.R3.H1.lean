import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R3

-- Credit: @ihor-sokoliuk

/-! # Concatenating Mersenne blocks along a quotient star chain

Related constructions by @galkatz373 and @pRizz use binary doubling and
Hansen schedules. This proof extends an arbitrary seed list in place,
retaining its entries and all earlier scaled blocks. No sorting or
assumption that the seed itself is a star chain is needed. -/

namespace OMA.StarBlocks

lemma extend {C : List ℕ} {u v : ℕ} (hc : IsAdditionChain C)
    (hl : C.getLast? = some u) (hv : v ∈ C) :
    IsAdditionChain (C ++ [u+v]) := by
  have hu := List.mem_of_getLast? hl
  have hv1 := hc.one_le_of_mem hv
  have le (w : ℕ) (hw : w ∈ C) : w ≤ u := by
    obtain ⟨L, he⟩ := List.getLast?_eq_some_iff.mp hl
    rw [he] at hw
    have hs := hc.2.1
    rw [he] at hs
    rcases List.mem_append.mp hw with h | h
    · exact ((List.pairwise_append.mp hs).2.2 _ h _ (List.mem_singleton_self _)).le
    · exact (List.mem_singleton.mp h).le
  refine ⟨by simp [hc.1], List.pairwise_append.mpr ⟨hc.2.1, by simp, ?_⟩, ?_⟩
  · intro w hw x hx
    rw [List.mem_singleton.mp hx]
    exact (le w hw).trans_lt (by omega)
  · intro x hx h1
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y, hy, z, hz, he⟩ := hc.2.2 _ h h1
      exact ⟨y, List.mem_append_left _ hy, z, List.mem_append_left _ hz, he⟩
    · exact ⟨u, List.mem_append_left _ hu, v, List.mem_append_left _ hv, List.mem_singleton.mp h⟩

lemma unit_steps (n : ℕ) : ∃ C : List ℕ, IsAdditionChain C ∧
    C.getLast? = some (n+1) ∧ C.length = n+1 := by
  induction n with
  | zero => exact ⟨[1], by decide, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨C, hc, hl, hlen⟩ := ih
    exact ⟨C ++ [n+1+1], extend hc hl (List.mem_of_head? hc.1), by simp, by simp [hlen]⟩

lemma optimal (n : ℕ) (hn : 0 < n) :
    ∃ C : List ℕ, IsAdditionChain C ∧ C.getLast? = some n ∧ C.length = additionChainLength n+1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C, hc, hl, hlen⟩ := unit_steps k
  have hne : (additionChainSteps (k+1)).Nonempty := ⟨k, C, hc, hl, hlen⟩
  exact Nat.sInf_mem hne

lemma shifts {C : List ℕ} {u : ℕ} (hc : IsAdditionChain C)
    (hl : C.getLast? = some u) (d : ℕ) :
    ∃ D : List ℕ, IsAdditionChain D ∧ D.getLast? = some (u*2^d) ∧
      D.length = C.length+d ∧ ∀ x ∈ C, x ∈ D := by
  induction d with
  | zero => exact ⟨C, hc, by simpa using hl, rfl, fun _ h => h⟩
  | succ d ih =>
    obtain ⟨D, hd, hlast, hlen, keep⟩ := ih
    refine ⟨D ++ [u*2^d + u*2^d], extend hd hlast (List.mem_of_getLast? hlast),
      ?_, ?_, fun _ h => List.mem_append_left _ (keep _ h)⟩
    · simp [pow_succ, mul_two, mul_add]
    · simp [hlen, Nat.add_assoc]

/-- The same concatenation identity is used in ScholzHansen.combine
in the prior public notes on this step. -/
lemma join (a b : ℕ) :
    (2^a - 1) * 2^b + (2^b - 1) = (2 : ℕ)^(a+b) - 1 := by
  have h : 1 ≤ (2 : ℕ)^b := Nat.one_le_two_pow
  have h' : 2^b ≤ (2 : ℕ)^a * 2^b :=
    Nat.le_mul_of_pos_left _ (by positivity)
  rw [pow_add, Nat.sub_mul, one_mul]
  omega

lemma append_block {C : List ℕ} {a b : ℕ} (hc : IsAdditionChain C)
    (hl : C.getLast? = some (2^a-1)) (hb : 2^b-1 ∈ C) :
    ∃ D : List ℕ, IsAdditionChain D ∧ D.getLast? = some (2^(a+b)-1) ∧
      D.length = C.length+b+1 ∧ ∀ x ∈ C, x ∈ D := by
  obtain ⟨L, hL, hend, hlen, keep⟩ := shifts hc hl b
  refine ⟨L ++ [(2^a-1)*2^b+(2^b-1)], extend hL hend (keep _ hb), ?_, ?_,
    fun _ hx => List.mem_append_left _ (keep _ hx)⟩
  · simp [join]
  · simp [hlen]

/-- Lift each prefix of the quotient chain. The invariant records every
earlier Mersenne block and all entries of the original seed chain. -/
lemma prefix_lift {m : ℕ} {C cs : List ℕ} (seed : IsAdditionChain C)
    (last : C.getLast? = some (2^m-1)) (chain : IsAdditionChain cs)
    (star : ∀ (i : ℕ) (hi : i+1 < cs.length), ∃ j ∈ cs, cs[i+1] = cs[i] + j)
    (i : ℕ) (hi : i < cs.length) :
    ∃ D : List ℕ, IsAdditionChain D ∧ D.getLast? = some (2^(m*cs[i])-1) ∧
      D.length = C.length + m*(cs[i]-1) + i ∧ (∀ x ∈ C, x ∈ D) ∧
      ∀ (j : ℕ) (hj : j ≤ i), 2^(m*cs[j]'(hj.trans_lt hi))-1 ∈ D := by
  induction i with
  | zero =>
    have head := chain.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at head
    refine ⟨C, seed, by simpa only [head, mul_one] using last, by simp [head],
      fun _ hx => hx, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa only [head, mul_one] using List.mem_of_getLast? last
  | succ i ih =>
    have hi' : i < cs.length := by omega
    obtain ⟨D, hd, hl, hlen, keep, marks⟩ := ih hi'
    obtain ⟨b, hb, step⟩ := star i hi
    obtain ⟨q, hq, eq⟩ := List.getElem_of_mem hb
    have pos : 1 ≤ cs[i] := chain.one_le_of_mem (List.getElem_mem hi')
    have earlier : q ≤ i := by
      by_contra! h
      rcases eq_or_lt_of_le (show i+1 ≤ q by omega) with e | e
      · subst q
        omega
      · have lt : cs[i+1] < cs[q] := List.pairwise_iff_getElem.mp chain.2.1 _ _ hi hq e
        omega
    have saved : 2^(m*b)-1 ∈ D := by
      rw [← eq]
      exact marks q earlier
    obtain ⟨E, he, hend, elen, sub⟩ := append_block hd hl saved
    have now : E.getLast? = some (2^(m*cs[i+1])-1) := by
      rw [step, Nat.mul_add]
      exact hend
    refine ⟨E, he, now, ?_, fun x hx => sub x (keep x hx), ?_⟩
    · rw [step, show cs[i]+b-1 = cs[i]-1+b by omega, Nat.mul_add]
      omega
    · intro j hj
      rcases eq_or_lt_of_le hj with e | e
      · subst j
        exact List.mem_of_getLast? now
      · exact sub _ (marks j (by omega))

/-- An exact entry count for the constructed extension, even for a
nonoptimal seed, with all original entries retained. -/
lemma lift_chain {m k r : ℕ} {C cs : List ℕ} (seed : IsAdditionChain C)
    (last : C.getLast? = some (2^m-1)) (chain : IsAdditionChain cs)
    (hl : cs.getLast? = some k) (hr : cs.length = r+1)
    (star : ∀ (i : ℕ) (hi : i+1 < cs.length), ∃ j ∈ cs, cs[i+1] = cs[i] + j) :
    ∃ D : List ℕ, IsAdditionChain D ∧ D.getLast? = some (2^(m*k)-1) ∧
      D.length = C.length + m*(k-1) + r ∧ ∀ x ∈ C, x ∈ D := by
  have h : r < cs.length := by omega
  have head : cs[r] = k := by
    rw [List.getLast?_eq_getElem?, show cs.length-1 = r by omega,
      List.getElem?_eq_getElem h, Option.some.injEq] at hl
    exact hl
  obtain ⟨D, hd, hend, hlen, keep, _⟩ := prefix_lift seed last chain star r h
  rw [head] at hend hlen
  exact ⟨D, hd, hend, hlen, keep⟩

end OMA.StarBlocks

theorem OMA.solution : OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R3.H1 := by
  intro m k r hm _ cs hc hl hr hs
  have hp : 0 < (2 : ℕ)^m-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')
  obtain ⟨C, seed, last, hseed⟩ := OMA.StarBlocks.optimal _ hp
  obtain ⟨D, hd, hend, hlen, _⟩ := OMA.StarBlocks.lift_chain seed last hc hl hr hs
  exact additionChainLength_le D hd hend (by omega)
