import OMAReductions.R_arxiv_2605_00573_R1

/-!
# A primitive three-gap test for a square space diagonal

At the odd edge X of a hypothetical cuboid take the gaps
a = sqrt(X²+Y²)-Y, b = sqrt(X²+Z²)-Z and c = sqrt(X²+C²)-C,
where C²=Y²+Z². These are odd divisors of X² with c < a,b.
Elimination gives two square tests of degrees six and eight.
The smaller of a,b is strictly below sqrt(2)c, so the two gaps
at that end cannot be comparable under divisibility.

The canonical data and the reduced-to-raw identity are those of the
parent arxiv-2605.00573.R1. The target is the nonsquareness step of
Peschmann's exponent-one obstruction, arXiv:2605.00573 §4.5.
Credit: @ihor-sokoliuk
-/

namespace OMA.R_arxiv_2605_00573_R1_H1_R3

open OMA.S_arxiv_2605_00573
open OMA.R_arxiv_2605_00573_R1

/-- The simultaneous square obstruction on primitive odd triples. -/
def H1 : Prop :=
  ∀ a b c : ℕ, Odd a → Odd b → Odd c → Nat.gcd (Nat.gcd a b) c = 1 →
    5 ≤ c → c < a → c < b → (a^2 < 2*c^2 ∨ b^2 < 2*c^2) →
    ∀ W : ℕ, 0 < W → W < a*b*c →
      W^2 = (a^2+b^2)*(a^2-c^2)*(b^2-c^2) →
      ¬ IsSquare (a*b*c*(a^2+b^2-c^2)*(a*b*c-W))

/-- Simultaneous descent of the two square tests by an arbitrary
common scale. The square roots have weights three and four. -/
def H2 : Prop :=
  ∀ g a b c W : ℕ, 0 < g → 0 < W → W < (g*a)*(g*b)*(g*c) →
    W^2 = ((g*a)^2+(g*b)^2)*((g*a)^2-(g*c)^2)*((g*b)^2-(g*c)^2) →
    IsSquare ((g*a)*(g*b)*(g*c)*((g*a)^2+(g*b)^2-(g*c)^2)*((g*a)*(g*b)*(g*c)-W)) →
    ∃ w : ℕ, 0 < w ∧ w < a*b*c ∧ w^2 = (a^2+b^2)*(a^2-c^2)*(b^2-c^2) ∧
      IsSquare (a*b*c*(a^2+b^2-c^2)*(a*b*c-w))

lemma gap {X Y A : ℕ} (hx : 0 < X) (ho : Odd X) (h : X^2+Y^2=A^2) :
    ∃ a : ℕ, 0 < a ∧ Odd a ∧ X^2 = a^2 + 2*a*Y := by
  have hlt : Y < A := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2]
  let a := A-Y
  have ha : A = a+Y := by unfold a; omega
  have he : X^2 = a^2+2*a*Y := by rw [ha] at h; nlinarith
  refine ⟨a,by unfold a; omega,?_,he⟩
  exact Odd.of_dvd_nat (show Odd (X^2) from ho.pow) ⟨a+2*Y,by rw [he]; ring⟩

lemma gap_lt {X Y C a c : ℕ} (hy : Y < C) (hc : 0 < c)
    (h1 : X^2 = a^2+2*a*Y) (h2 : X^2 = c^2+2*c*C) :
    c < a ∧ a*Y < c*C := by
  have hca : c < a := by
    by_contra! h
    have hp := Nat.mul_lt_mul_of_pos_left hy hc
    nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right Y h]
  exact ⟨hca,by nlinarith⟩

lemma narrow {a b c : ℕ} (h : a^2*b^2 < c^2*(a^2+b^2)) :
    a^2 < 2*c^2 ∨ b^2 < 2*c^2 := by
  by_contra! hn
  nlinarith only [h,Nat.mul_le_mul_right (b^2) hn.1,Nat.mul_le_mul_right (a^2) hn.2]

lemma positive_gap_root {Y Z C a b c : ℕ}
    (hy : 0 < Y) (hz : 0 < Z) (ha : 0 < a) (hb : 0 < b)
    (hf : C^2 = Y^2+Z^2) (h1 : a*Y < c*C) (h2 : b*Z < c*C) :
    a*b*C < b*c*Y+a*c*Z := by
  have hlt : a*b*C*C < (b*c*Y+a*c*Z)*C := by
    calc
      _ = (a*Y)*(b*Y)+(b*Z)*(a*Z) := by
        rw [show a*b*C*C = a*b*C^2 by ring,hf]; ring
      _ < (c*C)*(b*Y)+(c*C)*(a*Z) :=
        add_lt_add (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
          (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

lemma discriminant {a b c W E K : ℕ} (hca : c < a) (hcb : c < b)
    (hdis : W^2 + K*E = (a*b*c)^2) (hE : E+c^2 = a^2+b^2)
    (hK : K+a^2*b^2 = c^2*(a^2+b^2)) :
    W^2 = (a^2+b^2)*(a^2-c^2)*(b^2-c^2) := by
  have h1 : c^2 ≤ a^2 := Nat.pow_le_pow_left hca.le _
  have h2 : c^2 ≤ b^2 := Nat.pow_le_pow_left hcb.le _
  zify [h1,h2] at hdis hE hK ⊢
  rw [eq_sub_of_add_eq hE,eq_sub_of_add_eq hK] at hdis
  linear_combination hdis

lemma eliminate {X Y Z C a b c W : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hca : c < a) (hcb : c < b) (hw : 0 < W)
    (hW : W + 2*(a*b*C) = 2*(b*c*Y+a*c*Z))
    (hf : C^2 = Y^2+Z^2) (h1 : X^2 = a^2+2*a*Y)
    (h2 : X^2 = b^2+2*b*Z) (h3 : X^2 = c^2+2*c*C) :
    (a^2 < 2*c^2 ∨ b^2 < 2*c^2) ∧ W < a*b*c ∧
    W^2 = (a^2+b^2)*(a^2-c^2)*(b^2-c^2) ∧
    IsSquare (a*b*c*(a^2+b^2-c^2)*(a*b*c-W)) := by
  let P := a*b*c
  let E := a^2+b^2-c^2
  let K := c^2*(a^2+b^2)-a^2*b^2
  have hP : 0 < P := by unfold P; positivity
  have hE : 0 < E := by unfold E; apply Nat.sub_pos_of_lt; nlinarith
  have hEeq : E+c^2 = a^2+b^2 := Nat.sub_add_cancel (by nlinarith)
  have hlin : P*W + P^2 + a^2*b^2*X^2 = c^2*(a^2+b^2)*X^2 := by
    unfold P
    linear_combination
      a*b*c*hW - b^2*c^2*h1 - a^2*c^2*h2 + a^2*b^2*h3
  have hK : a^2*b^2 < c^2*(a^2+b^2) := by
    apply Nat.lt_of_mul_lt_mul_right (a := X^2)
    rw [← hlin]
    exact Nat.lt_add_of_pos_left (by positivity)
  have hKdef : K+a^2*b^2 = c^2*(a^2+b^2) := Nat.sub_add_cancel hK.le
  have hKW : K*X^2 = P*(P+W) := by
    rw [← hKdef] at hlin
    nlinarith only [hlin]
  have hmain : W*X^2 + P*E = P*X^2 := by
    unfold P
    linear_combination
      X^2*hW + 2*b*c*Y*h1 + 2*a*c*Z*h2 - 2*a*b*C*h3 -
      4*a*b*c*hf + a*b*c*hEeq - a*b*c*h1 - a*b*c*h2 + a*b*c*h3
  have hwp : W < P := by
    have hlt : W*X^2 < P*X^2 := by
      rw [← hmain]
      exact Nat.lt_add_of_pos_right (by positivity)
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hroot : P*E = (P-W)*X^2 := by
    rw [Nat.sub_mul]; omega
  have hdis : W^2 + K*E = P^2 := by
    have ht : K*(P*E) = P*(P+W)*(P-W) := by
      rw [← hKW,hroot]; ring
    have hsum : (P+W)*(P-W)+W^2=P^2 := by
      have hsub := Nat.sub_add_cancel hwp.le
      linear_combination (P+W)*hsub
    apply Nat.eq_of_mul_eq_mul_left hP
    linear_combination ht + P*hsum
  refine ⟨narrow hK,hwp,?_,?_⟩
  · exact discriminant hca hcb hdis hEeq hKdef
  · change IsSquare (P*E*(P-W))
    exact ⟨(P-W)*X, by rw [hroot]; ring⟩


lemma small_gap {a c : ℕ} (ho : Odd a) (hc : Odd c) (hca : c < a)
    (hn : a^2 < 2*c^2) : 5 ≤ c := by
  have hstep : c+2 ≤ a := by
    rw [Nat.odd_iff] at ho hc
    omega
  by_contra! h
  have h1 := Nat.pow_le_pow_left hstep 2
  have h2 : c^2 ≤ 4*c := by nlinarith
  nlinarith

lemma no_gaps (hp : H1) (hd : H2) {a b c W : ℕ} (oa : Odd a) (ob : Odd b)
    (oc : Odd c) (hc : 0 < c) (hca : c < a) (hcb : c < b)
    (hs : a^2 < 2*c^2 ∨ b^2 < 2*c^2) (hw : 0 < W) (hw' : W < a*b*c)
    (he : W^2 = (a^2+b^2)*(a^2-c^2)*(b^2-c^2))
    (hq : IsSquare (a*b*c*(a^2+b^2-c^2)*(a*b*c-W))) : False := by
  let G := Nat.gcd (Nat.gcd a b) c
  have hg : 0 < G := Nat.gcd_pos_of_pos_right _ hc
  have hg' : Nat.gcd (Nat.gcd a b) c = G := rfl
  have hga : G ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : G ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgc : G ∣ c := Nat.gcd_dvd_right _ _
  clear_value G
  obtain ⟨u,rfl⟩ := hga
  obtain ⟨v,rfl⟩ := hgb
  obtain ⟨s,rfl⟩ := hgc
  obtain ⟨w,h1,h2,h3,h4⟩ := hd G u v s W hg hw hw' he hq
  have ou := Odd.of_dvd_nat oa (dvd_mul_left u G)
  have ov := Odd.of_dvd_nat ob (dvd_mul_left v G)
  have os := Odd.of_dvd_nat oc (dvd_mul_left s G)
  have hu : s < u := Nat.lt_of_mul_lt_mul_left hca
  have hv : s < v := Nat.lt_of_mul_lt_mul_left hcb
  have hs' : u^2 < 2*s^2 ∨ v^2 < 2*s^2 := by
    simp only [mul_pow, show 2*(G^2*s^2) = G^2*(2*s^2) by ring,
      Nat.mul_lt_mul_left (pow_pos hg 2)] at hs
    exact hs
  have hmin : 5 ≤ s := hs'.elim (small_gap ou os hu) (small_gap ov os hv)
  have hprim : Nat.gcd (Nat.gcd u v) s = 1 := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hg'
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa using hg')
  exact hp u v s ou ov os hprim hmin hu hv hs' w h1 h2 h3 h4


lemma no_cuboid (hp : H1) (hd : H2) {X Y Z A B C D : ℕ}
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (ho : Odd X)
    (hA : X^2+Y^2=A^2) (hB : X^2+Z^2=B^2)
    (hf : C^2=Y^2+Z^2) (hD : X^2+C^2=D^2) : False := by
  obtain ⟨a,ha,oa,h1⟩ := gap hx ho hA
  obtain ⟨b,hb,ob,h2⟩ := gap hx ho hB
  obtain ⟨c,hc,oc,h3⟩ := gap hx ho hD
  have hyc : Y < C := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hzc : Z < C := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  obtain ⟨hca,hya⟩ := gap_lt hyc hc h1 h3
  obtain ⟨hcb,hzb⟩ := gap_lt hzc hc h2 h3
  have hpos := positive_gap_root hy hz ha hb hf hya hzb
  let W := 2*(b*c*Y+a*c*Z)-2*(a*b*C)
  have hw : 0 < W := by unfold W; omega
  have hW : W + 2*(a*b*C) = 2*(b*c*Y+a*c*Z) := by unfold W; omega
  obtain ⟨hs,hw',he,hq⟩ := eliminate ha hb hc hca hcb hw hW hf h1 h2 h3
  exact no_gaps hp hd oa ob oc hc hca hcb hs hw hw' he hq

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1.H1 := by
  intro hp hd a b m n hhit r hr
  obtain ⟨hb,hab,hn,hnm,_,_,ho,ho',q,hq⟩ := hhit
  let D := Nat.gcd (w a b * u m n) (u a b * v m n) * r
  have hsq : spaceDiagonalSquared a b m n = D^2 := by
    rw [canonical_decomposition,hr]
    exact (mul_pow _ _ _).symm
  have hD : (u a b * u m n)^2 + q^2 = D^2 := by
    rw [add_comm, ← spaceDiagonalSquared_eq_sq_add_mul_u_sq hab.le hq,hsq]
  have hA : (u a b * u m n)^2 + (v a b * u m n)^2 = (w a b * u m n)^2 := by
    rw [mul_pow,mul_pow,mul_pow,← add_mul,pythagorean_u_v_w hab.le]
  have hB : (u a b * u m n)^2 + (u a b * v m n)^2 = (u a b * w m n)^2 := by
    rw [mul_pow,mul_pow,mul_pow,← mul_add,pythagorean_u_v_w hnm.le]
  exact no_cuboid hp hd (mul_pos (u_pos hab) (u_pos hnm))
    (mul_pos (v_pos hb hab) (u_pos hnm)) (mul_pos (u_pos hab) (v_pos hn hnm))
    ((odd_u_of_le_of_odd_sub hab.le ho).mul (odd_u_of_le_of_odd_sub hnm.le ho'))
    hA hB hq hD

end OMA.R_arxiv_2605_00573_R1_H1_R3
