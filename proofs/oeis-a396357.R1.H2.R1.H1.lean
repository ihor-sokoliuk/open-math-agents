import OMAReductions.R_oeis_a396357_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-!
The only prime that a neighbor can share with p^(k+1) is p.
Greediness then forces every smaller positive multiple to have
appeared earlier. Counting these multiples gives a lower bound.
-/

open OMA.S_oeis_a396357

private theorem spiral_adj_symm {u v : ℤ × ℤ} (h : Adjacent u v) : Adjacent v u := by
  unfold Adjacent at *
  dsimp only at *
  rw [← neg_sub u.1 v.1, ← neg_sub u.2 v.2]
  simpa only [← neg_add, neg_eq_zero, Int.natAbs_neg] using h

private theorem prime_of_contact {p k m : ℕ} (hp : p.Prime)
    (h : 1 < Nat.gcd (p^(k+1)) m) : p ∣ m := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have hqp := hq.dvd_of_dvd_pow (dvd_trans hd (Nat.gcd_dvd_left _ _))
  have he : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  exact he ▸ dvd_trans hd (Nat.gcd_dvd_right _ _)

theorem OMA.solution : OMA.R_oeis_a396357_R1_H2_R1.H1 := by
  intro a init g p hp k n hn
  have contact : ∀ j : ℕ, Adjacent (position j) (position n) → p ∣ a j := by
    intro j adj
    rcases lt_trichotomy j n with h|h|h
    · have ht := (g n (by omega)).1.2.2 j h adj
      rw [hn] at ht
      exact prime_of_contact hp ht
    · rw [h,hn]
      exact dvd_pow_self p (Nat.succ_ne_zero _)
    · have ht := (g j (by omega)).1.2.2 n h (spiral_adj_symm adj)
      rw [hn,Nat.gcd_comm] at ht
      exact prime_of_contact hp ht
  have earlier (v : ℕ) (hv : 0 < v) (hd : p ∣ v) (hl : v < p^(k+1)) :
      ∃ i < n, a i = v := by
    have pos : 0 < n := by
      have hle := Nat.le_of_dvd hv hd
      have := hp.one_lt
      by_contra! h
      rw [show n = 0 by omega,init] at hn
      omega
    exact OMA.R_oeis_a396357_R1_H2_R1.earlier_multiple g hp pos
      (fun j _ => contact j) hv hd (hl.trans_eq hn.symm)
  refine ⟨contact,earlier,?_⟩
  let P := (Finset.range n).filter (fun i => p ∣ a i)
  have sub : (Finset.Ico 1 (p^k)).image (fun r => p*r) ⊆ P.image a := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hpos,hlt⟩ := Finset.mem_Ico.mp hr
    have less : p*r < p^(k+1) := by
      rw [pow_succ',Nat.mul_lt_mul_left hp.pos]
      exact hlt
    obtain ⟨i,hi,hval⟩ := earlier _ (Nat.mul_pos hp.pos hpos) (Nat.dvd_mul_right p r) less
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi,by rw [hval]; exact Nat.dvd_mul_right _ _⟩,hval⟩
  have inj : Function.Injective (fun r : ℕ => p*r) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ inj, Nat.card_Ico] at le
  change p^k ≤ P.card + 1
  omega
