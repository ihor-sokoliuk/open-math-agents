import OMAReductions.R_mo_282159_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. Inspired by the dyadic half-block experiments reported
in the notes on mo-282159.R1.H2.R1.H2. We eliminate three successive updates
before truncating. This makes a factor of sixteen visible in the numerator
difference, even for inputs agreeing only in parity. The two bits left after
division pay for the fixed factor four at the next block boundary.
-/

namespace OMA.R_mo_282159_R1_H2_R1_H2_R2

/-- A finite graph for each k. Blocks are numbered backwards from the endpoint.
The two vertices in block r are the input x and the output y of three updates.
An edge connecting successive blocks uses just one linear congruence in x. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let L := 2^k
    let P := fun r : ℕ => 2^(k+1) * 2^(r.factorial.factorization 2)
    let T := 16 * P (L-1)
    ∀ s d : ℕ, s < T → d < T → 4*L ∣ s → d%2 = 1 →
    ∀ x y : ℕ → ℕ,
      (∀ r : ℕ, r < L →
        let i := s + 4*(L-1-r) + 1
        let a := x r * (x r + i + d)
        let b := a * (a + i*(i+1+d))
        let m := i^2 * (i+1)
        x r < P r ∧ y r < 4*P r ∧
        m^2*(i+2)*y r ≡ b * (b + m*(i+2+d)) [MOD 16*P r] ∧
        (0 < r → (i+3)*x (r-1) ≡ y r*(y r+(i+3)+d) [MOD 4*P r])) →
      2^(k+3) ∣ y 0 * (y 0 + d)

/-- Uniform continuity of the cleared three-step numerator with a four-bit gain. -/
def H2 : Prop :=
  ∀ i d p x z : ℕ, i%4 = 1 → d%2 = 1 → 2 ∣ p → x ≡ z [MOD p] →
    let a := fun u : ℕ => u * (u + i + d)
    let b := fun u : ℕ => a u * (a u + i*(i+1+d))
    let f := fun u : ℕ => b u * (b u + i^2*(i+1)*(i+2+d))
    f x ≡ f z [MOD 16*p]

lemma triple (i d x u v y : ℕ) (h : i*u = x*(x+i+d))
    (j : (i+1)*v = u*(u+(i+1)+d)) (l : (i+2)*y = v*(v+(i+2)+d)) :
    let a := x * (x+i+d)
    let b := a * (a + i*(i+1+d))
    let m := i^2 * (i+1)
    m^2*(i+2)*y = b*(b + m*(i+2+d)) := by
  dsimp only
  have e : i*u*(i*u+i*(i+1+d)) = (i^2*(i+1))*v := by
    rw [mul_assoc (i^2) (i+1), j]
    ring
  rw [← h, e, mul_assoc _ (i+2), l]
  ring

lemma denominator (i : ℕ) (hi : i%4 = 1) : 4 ∣ (i^2*(i+1))^2*(i+2) := by
  have t : 2 ∣ i+1 := by omega
  have u : 2 ∣ i^2*(i+1) := dvd_mul_of_dvd_right t _
  exact dvd_mul_of_dvd_left (show 2^2 ∣ _ from pow_dvd_pow_of_dvd u 2) _

lemma budget (k r s : ℕ) (hr : r < 2^k) (hp : 0 < r) (hs : 4*2^k ∣ s) :
    let P := fun t : ℕ => 2^(k+1) * 2^(t.factorial.factorization 2)
    4*P r ∣ (s + 4*(2^k-1-r) + 1 + 3) * P (r-1) := by
  intro P
  have rh : 2^(r.factorization 2) ∣ r :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  have rk : 2^(r.factorization 2) ∣ 2^k :=
    pow_dvd_pow _ (Nat.factorization_le_of_le_pow hr.le)
  have hh : 4*2^(r.factorization 2) ∣ s + 4*(2^k-1-r) + 1 + 3 := by
    rw [show s + 4*(2^k-1-r) + 1 + 3 = s + 4*(2^k-r) by omega]
    exact dvd_add ((Nat.mul_dvd_mul_left 4 rk).trans hs) (Nat.mul_dvd_mul_left 4 (Nat.dvd_sub rk rh))
  have eq : P r = 2^(r.factorization 2) * P (r-1) := by
    unfold P
    have fr : r.factorial = r*(r-1).factorial := by
      cases r with
      | zero => omega
      | succ r => exact Nat.factorial_succ r
    rw [fr, Nat.factorization_mul hp.ne' (Nat.factorial_pos _).ne', Finsupp.add_apply, pow_add]
    ring
  rw [eq, ← mul_assoc]
  exact Nat.mul_dvd_mul hh (dvd_refl _)

lemma small (d i x y : ℕ) (hd : d%2 = 1) (hi : i%4 = 3)
    (h : i*y = x*(x+i+d)) : 4 ∣ y*(y+d) := by
  have e : i*y ≡ x*(x+i+d) [MOD 4] := by rw [h]
  have u : i%4 * (y%4) ≡ x%4 * (x%4+i%4+d%4) [MOD 4] :=
    ((Nat.mod_modEq i 4).mul (Nat.mod_modEq y 4)).trans
      (e.trans ((Nat.mod_modEq x 4).mul
        (((Nat.mod_modEq x 4).add (Nat.mod_modEq i 4)).add (Nat.mod_modEq d 4))).symm)
  have fin : ∀ a b c : Fin 4, c.val%2 = 1 →
      3*b.val ≡ a.val*(a.val+3+c.val) [MOD 4] → 4 ∣ b.val*(b.val+c.val) := by decide
  rw [hi] at u
  have v := fin ⟨x%4, by omega⟩ ⟨y%4, by omega⟩ ⟨d%4, by omega⟩ (by dsimp; omega) u
  exact (((Nat.mod_modEq y 4).mul
    ((Nat.mod_modEq y 4).add (Nat.mod_modEq d 4))).dvd_iff (dvd_refl 4)).mp v


lemma graph (gain : H2) (s d k : ℕ) (w : ℕ → ℕ)
    (hs : 4*2^k ∣ s) (hd : d%2 = 1)
    (law : ∀ i : ℕ, 0 < i → i < s+4*2^k → i*w (i+1) = w i*(w i+i+d)) :
    let L := 2^k
    let P := fun t : ℕ => 2^(k+1) * 2^(t.factorial.factorization 2)
    let T := 16 * P (L-1)
    let I := fun t : ℕ => s + 4*(L-1-t) + 1
    let x := fun t : ℕ => w (I t) % P t
    let y := fun t : ℕ => w (I t+3) % (4*P t)
    ∀ r : ℕ, r < L →
      let i := s%T + 4*(L-1-r) + 1
      let a := x r * (x r + i + d%T)
      let b := a * (a + i*(i+1+d%T))
      let m := i^2 * (i+1)
      x r < P r ∧ y r < 4*P r ∧
      m^2*(i+2)*y r ≡ b * (b + m*(i+2+d%T)) [MOD 16*P r] ∧
      (0 < r → (i+3)*x (r-1) ≡ y r*(y r+(i+3)+d%T) [MOD 4*P r]) := by
  intro L P T I x y r hr i a b m
  have hL : r ≤ L-1 := by omega
  have dvdT : 16*P r ∣ T := by
    have le := (Nat.factorization_le_iff_dvd (Nat.factorial_pos r).ne'
      (Nat.factorial_pos (L-1)).ne').mpr (Nat.factorial_dvd_factorial hL)
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (le 2)))
  have ci : i ≡ I r [MOD 16*P r] :=
    (((Nat.mod_modEq s T).of_dvd dvdT).add_right _).add_right _
  have cd := (Nat.mod_modEq d T).of_dvd dvdT
  have ip : 0 < I r := by unfold I; omega
  have bound : I r + 3 ≤ s+4*2^k := by unfold I; change _ ≤ s+4*L; omega
  have ipar : I r % 4 = 1 := by
    have : 4 ∣ s := (dvd_mul_right _ _).trans hs
    unfold I
    omega
  have pp : 0 < P r := by unfold P; positivity
  have pe : 2 ∣ P r := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k+1 ≠ 0)) _
  have cy : y r ≡ w (I r+3) [MOD 4*P r] := Nat.mod_modEq _ _
  refine ⟨Nat.mod_lt _ pp, Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · let M := (I r)^2*(I r+1)
    let A := x r*(x r+I r+d)
    let B := A*(A+I r*(I r+1+d))
    have cm : m ≡ M [MOD 16*P r] := (ci.pow 2).mul (ci.add_right 1)
    have ca : a ≡ A [MOD 16*P r] := ((ci.add_left _).add cd).mul_left _
    have cb : b ≡ B [MOD 16*P r] := ca.mul (ca.add (ci.mul ((ci.add_right 1).add cd)))
    have left := ((cm.pow 2).mul (ci.add_right 2)).mul_right (y r)
    have right := cb.mul (cb.add (cm.mul ((ci.add_right 2).add cd)))
    have scale : 16*P r ∣ M^2*(I r+2)*(4*P r) := by
      rw [show 16*P r = 4*(4*P r) by ring]
      exact Nat.mul_dvd_mul (denominator _ ipar) (dvd_refl _)
    have move := (cy.mul_left' (M^2*(I r+2))).of_dvd scale
    have bring := gain (I r) d (P r) (x r) (w (I r)) ipar hd pe (Nat.mod_modEq _ _)
    have t := triple (I r) d (w (I r)) (w (I r+1)) (w (I r+2)) (w (I r+3))
      (law _ ip (by omega)) (law _ (by omega) (by omega)) (law _ (by omega) (by omega))
    apply (left.trans move).trans
    unfold M
    rw [t]
    exact (Nat.ModEq.symm bring).trans right.symm
  · intro hp
    have lo : 4*P r ∣ 16*P r := Nat.mul_dvd_mul (by decide : 4 ∣ 16) (dvd_refl _)
    have low := (ci.of_dvd lo).add_right 3
    have toNext : I (r-1) = I r+3+1 := by unfold I; omega
    have scale : 4*P r ∣ (I r+3)*P (r-1) := budget k r s hr hp hs
    have cross := (((Nat.mod_modEq (w (I (r-1))) (P (r-1))).mul_left' (I r+3))).of_dvd scale
    change (I r+3)*x (r-1) ≡ (I r+3)*w (I (r-1)) [MOD 4*P r] at cross
    have hstrict : I r + 3 < s + 4*2^k := by unfold I; change _ < s+4*L; omega
    rw [toNext, law _ (by omega) hstrict] at cross
    exact ((low.mul_right _).trans cross).trans (cy.mul ((cy.add low).add (cd.of_dvd lo))).symm

theorem main : H1 → H2 → OMA.R_mo_282159_R1_H2_R1.H2 := by
  intro cover gain d w n e hd _ _ hn law _ _ div
  by_cases big : 3 ≤ e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' big
    let L := 2^k
    let P := fun t : ℕ => 2^(k+1) * 2^(t.factorial.factorization 2)
    let T := 16 * P (L-1)
    let s := n - 4*L
    have eq : 2^(k+3) = 8*L := by unfold L; rw [pow_add]; ring
    rw [eq] at div ⊢
    have len : 4*L ≤ n := by have := Nat.le_of_dvd hn div; omega
    have last : s+4*L = n := by unfold s; omega
    have hs : 4*L ∣ s := Nat.dvd_sub (dvd_trans (by exact ⟨2, by ring⟩ : 4*L ∣ 8*L) div) (dvd_refl _)
    have p0 : 4*P 0 = 8*L := by simp [P, L, pow_succ]; ring
    have ht : 8*L ∣ T := by
      unfold T P L
      rw [pow_succ]
      exact ⟨4*2^((2^k-1).factorial.factorization 2), by ring⟩
    have ht2 : 2 ∣ T := dvd_trans (by exact ⟨4*L, by ring⟩ : 2 ∣ 8*L) ht
    have ht4 : 4*L ∣ T := dvd_trans (by exact ⟨2, by ring⟩ : 4*L ∣ 8*L) ht
    have tp : 0 < T := by unfold T P; positivity
    have ds : 4*L ∣ s%T := ((Nat.mod_modEq s T).dvd_iff ht4).mpr hs
    have dd : (d%T)%2 = 1 := ((Nat.mod_modEq d T).of_dvd ht2).trans (show d ≡ 1 [MOD 2] from hd)
    have edges := graph gain s d k w hs hd (by change ∀ i : ℕ, 0 < i → i < s+4*L → _; rw [last]; exact law)
    let I := fun t : ℕ => s + 4*(L-1-t) + 1
    let x := fun t : ℕ => w (I t) % P t
    let y := fun t : ℕ => w (I t+3) % (4*P t)
    have done := cover k (s%T) (d%T) (Nat.mod_lt _ tp) (Nat.mod_lt _ tp) ds dd x y edges
    have il : I 0 + 3 = n := by
      have : 0 < L := by unfold L; positivity
      unfold I
      omega
    have cy : y 0 ≡ w n [MOD 8*L] := by unfold y; rw [il, p0]; exact Nat.mod_modEq _ _
    rw [eq] at done
    exact ((cy.mul (cy.add ((Nat.mod_modEq d T).of_dvd ht))).dvd_iff (dvd_refl _)).mp done
  · have he : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases he with rfl | rfl | rfl
    · simp
    · change 2 ∣ _
      rcases Nat.even_or_odd (w n) with h | h
      · exact dvd_mul_of_dvd_left h.two_dvd _
      · exact dvd_mul_of_dvd_right (by obtain ⟨t, ht⟩ := h; omega : 2 ∣ w n+d) _
    · change 4 ∣ n at div
      have h := law (n-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hn] at h
      exact small d _ _ _ hd (by omega) h

end OMA.R_mo_282159_R1_H2_R1_H2_R2
