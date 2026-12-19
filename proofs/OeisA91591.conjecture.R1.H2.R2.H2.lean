import OMAReductions.R_OeisA91591_conjecture_R1_H2_R2

/-!
# Short symmetric prime decompositions

All admissible offsets j have the same parity. Offsets 1 and 3 cannot both
occur because one of h-1, h+1 and h-3 is divisible by 3. Consequently
j ↦ max 1 (j/2) is injective on these offsets and takes values in [1,w/2].
-/

open Finset

theorem OMA.solution : OMA.R_OeisA91591_conjecture_R1_H2_R2.H2 := by
  intro h w hw hcut
  let J := (Icc 1 w).filter fun j => (h-j).Prime ∧ (h+j).Prime
  have hgood : ∀ j ∈ J, 1 ≤ j ∧ j ≤ w ∧ (h-j) % 2 = 1 ∧ ¬ 3 ∣ h-j ∧ ¬ 3 ∣ h+j := by
    intro j hj
    obtain ⟨hj, hl, hu⟩ := mem_filter.mp hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have he := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
    refine ⟨hj₁, hj₂, he, ?_, ?_⟩
    · intro hd
      rcases (Nat.dvd_prime hl).mp hd with heq | heq <;> omega
    · intro hd
      rcases (Nat.dvd_prime hu).mp hd with heq | heq <;> omega
  have h13 : 1 ∈ J → 3 ∈ J → False := by
    intro h1 h3
    obtain ⟨_, _, _, h₁, h₂⟩ := hgood 1 h1
    obtain ⟨_, _, _, h₃, _⟩ := hgood 3 h3
    have hmod : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
    rcases hmod with he | he | he
    · exact h₃ ⟨h/3-1, by omega⟩
    · exact h₁ ⟨h/3, by omega⟩
    · exact h₂ ⟨h/3+1, by omega⟩
  have hbound : J.card ≤ (Icc 1 (w/2)).card := by
    apply card_le_card_of_injOn (fun j => max 1 (j/2))
    · intro j hj
      obtain ⟨_,h,_,_,_⟩ := hgood j hj
      change max 1 (j/2) ∈ Icc 1 (w/2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj he
      change max 1 (i/2) = max 1 (j/2) at he
      obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩ := hgood i hi
      obtain ⟨hj₁,hj₂,hj₃,hj₄,hj₅⟩ := hgood j hj
      have hcases : i = j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by omega
      rcases hcases with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact (h13 hi hj).elim
      · exact (h13 hj hi).elim
  simpa using hbound

