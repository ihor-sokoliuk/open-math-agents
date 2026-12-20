import OMAReductions.R_mo_388795_R3_H2_R1

/-!
# First violation for a prefix count with unit increments

Minimize the total and then the left cut. Deleting one unit on the right
proves that the excess equals one. Comparing with all smaller totals and
earlier cuts gives the three strict block inequalities.
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_mo_388795_R3_H2_R1.H3 := by
  classical
  intro f hstep hbase hbad
  let P (t a : ℕ) := ∃ b, 97 ≤ a ∧ 97 ≤ b ∧ a+b=t ∧ f a + f b < f t
  have hex : ∃ t, ∃ a, P t a := by
    obtain ⟨a, b, ha, hb, h⟩ := hbad
    exact ⟨a+b, a, b, ha, hb, rfl, h⟩
  let t := Nat.find hex
  have hcut : ∃ a, P t a := Nat.find_spec hex
  let x := Nat.find hcut
  have hx : P t x := Nat.find_spec hcut
  obtain ⟨y, hx97, hy97, ht, h⟩ := hx
  have hxy : x ≤ y := Nat.find_min' hcut
    ⟨x, hy97, hx97, by omega, by rw [Nat.add_comm (f y)]; exact h⟩
  have hprev (i j : ℕ) (hi : 97 ≤ i) (hj : 97 ≤ j) (hlt : i+j < t) :
      f (i+j) ≤ f i + f j := by
    by_contra! hgt
    exact (Nat.find_min hex hlt) ⟨i, j, hi, hj, rfl, hgt⟩
  have hslide (d : ℕ) (hd : 0 < d) (hx' : d+97 ≤ x) : f t ≤ f (x-d) + f (y+d) := by
    by_contra! hf
    exact (Nat.find_min hcut (show x-d < x by omega)) ⟨y+d, by omega, by omega, by omega, hf⟩
  have hyl : 97 < y := by
    by_contra! hy
    have hxe : x = 97 := by omega
    have hye : y = 97 := by omega
    have hte : t = 194 := by omega
    rw [hxe, hye, hte] at h
    omega
  have hstep' (n : ℕ) (hn : 0 < n) : f (n-1) ≤ f n ∧ f n ≤ f (n-1) + 1 := by
    simpa only [Nat.sub_add_cancel hn] using hstep (n-1)
  have ht1 := hstep' t (by omega)
  have hy1 := hstep' y (by omega)
  have hshort := hprev x (y-1) hx97 (by omega) (by omega)
  rw [show x+(y-1)=t-1 by omega] at hshort
  have hmon : Monotone f := monotone_nat_of_le_succ fun i => (hstep i).1
  refine ⟨x, y, hx97, hxy, hyl, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; omega
  · rw [ht]; omega
  · intro hxl
    have hx1 := hstep' x (by omega)
    have hy2 := hstep y
    have hj := hslide 1 (by decide) (by omega)
    have hk := hprev (x-1) y (by omega) hy97 (by omega)
    rw [show x-1+y=t-1 by omega] at hk
    omega
  · intro d hd hl
    have hi := hprev (x-d) y (by omega) hy97 (by omega)
    rw [show x-d+y=t-d by omega] at hi
    have := hmon (Nat.sub_le x d)
    rw [ht]
    omega
  · intro d hd hl
    have hi := hprev x (y-d) hx97 (by omega) (by omega)
    rw [show x+(y-d)=t-d by omega] at hi
    have := hmon (Nat.sub_le y d)
    rw [ht]
    omega
  · intro d hd hl
    have hi := hslide d hd hl
    have := hmon (Nat.sub_le x d)
    omega
  · intro i j hi hj he
    have hk := hprev i j hi hj (by omega)
    rw [show i+j=t-1 by omega] at hk
    omega
