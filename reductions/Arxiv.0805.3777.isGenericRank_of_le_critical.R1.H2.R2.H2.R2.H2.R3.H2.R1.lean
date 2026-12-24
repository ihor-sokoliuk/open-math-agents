import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3

-- Credit: @ihor-sokoliuk

/-!
Use the linear dual of the tangent map, with no complex conjugation.
On the prescribed grid the coefficients are integral, so every nonzero
complex obstruction gives a nonzero integral one by rational projection
and simultaneous clearing of denominators.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3_H2_R1

/-- Tangent spanning is equivalent to triviality of the common contraction kernel. -/
def H1 : Prop :=
  ∀ a b c r : ℕ, ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
    (∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) ↔
    (∀ A : Fin a → Fin b → Fin c → ℂ,
      (∀ t i, (∑ j, ∑ k, A i j k * (y t j * z t k)) = 0) →
      (∀ t j, (∑ i, ∑ k, A i j k * (x t i * z t k)) = 0) →
      (∀ t k, (∑ i, ∑ j, A i j k * (x t i * y t j)) = 0) →
      ∀ i j k, A i j k = 0)

/-- A grid detecting every nonzero integral trilinear form in the remaining formats. -/
def H2 : Prop := ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (c=b+(a-3) → ∀ d y t : ℕ, 42≤d → 16*y+5*d=4*d*d+2 → 1+12*t≤2*(4*d+y+13) →
      a=2*d+16 → b≠2*d+y+2*t) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ A : Fin a → Fin b → Fin c → ℤ,
        (∀ t i, (∑ j, ∑ k, A i j k * (((y t j).val : ℤ) * ((z t k).val : ℤ))) = 0) →
        (∀ t j, (∑ i, ∑ k, A i j k * (((x t i).val : ℤ) * ((z t k).val : ℤ))) = 0) →
        (∀ t k, (∑ i, ∑ j, A i j k * (((x t i).val : ℤ) * ((y t j).val : ℤ))) = 0) →
        ∀ i j k, A i j k = 0

theorem integral_projection {I : Type} [Fintype I] (v : I → ℂ) (i : I) (hi : v i ≠ 0) :
    ∃ f : ℂ →ₗ[ℚ] ℚ, f (v i) ≠ 0 ∧ ∀ j, ∃ m : ℤ, f (v j) = m := by
  classical
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ hi
  let d : ℕ := ∏ j, (g (v j)).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (g (v j)).den_ne_zero
  refine ⟨(d : ℚ) • g, ?_, ?_⟩
  · change (d : ℚ) * g (v i) ≠ 0
    exact mul_ne_zero (by exact_mod_cast hd) hg
  · intro j
    obtain ⟨k,hk⟩ : (g (v j)).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨(g (v j)).num * k, ?_⟩
    change (d : ℚ) * g (v j) = _
    have hq := (div_eq_iff (by exact_mod_cast (g (v j)).den_ne_zero :
      ((g (v j)).den : ℚ) ≠ 0)).mp (g (v j)).num_div_den
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm, ← mul_assoc, ← hq]

theorem project_contraction {p q : ℕ} (f : ℂ →ₗ[ℚ] ℚ) (A : Fin p → Fin q → ℂ)
    (B : Fin p → Fin q → ℤ) (x : Fin p → ℕ) (y : Fin q → ℕ)
    (hB : ∀ i j, f (A i j) = B i j)
    (hz : (∑ i, ∑ j, A i j * ((x i : ℂ) * (y j : ℂ))) = 0) :
    (∑ i, ∑ j, B i j * ((x i : ℤ) * (y j : ℤ))) = 0 := by
  have hf (z : ℂ) (n m : ℕ) : f (z * ((n : ℂ) * (m : ℂ))) = f z * ((n : ℚ) * (m : ℚ)) := by
    have h := map_nsmul f (n*m) z
    simp only [nsmul_eq_mul, Nat.cast_mul] at h
    rw [mul_comm z, h, mul_comm]
  have hh := congrArg f hz
  simp only [map_sum,hf,hB,map_zero] at hh
  exact_mod_cast hh

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3.H2 := by
  intro dual cover a b c ha hb hc hcrit e1 e2 e3 e4 r D
  obtain ⟨x,y,z,h⟩ := cover a b c ha hb hc hcrit e1 e2 e3 e4
  refine ⟨x,y,z,(dual a b c r (fun t i => ((x t i).val : ℂ))
    (fun t j => ((y t j).val : ℂ)) (fun t k => ((z t k).val : ℂ))).mpr ?_⟩
  intro A h1 h2 h3 i j k
  by_contra hne
  obtain ⟨f,hf,hB⟩ := integral_projection
    (fun p : Fin a × Fin b × Fin c => A p.1 p.2.1 p.2.2) (i,j,k) hne
  choose B hB using hB
  let V := fun i j k => B (i,j,k)
  have eq (i j k) : f (A i j k) = (V i j k : ℚ) := hB (i,j,k)
  have hzero := h V
    (fun t i => project_contraction f (A i) (V i)
      (fun j => (y t j).val) (fun k => (z t k).val) (eq i) (h1 t i))
    (fun t j => project_contraction f (fun i => A i j) (fun i => V i j)
      (fun i => (x t i).val) (fun k => (z t k).val) (fun i => eq i j) (h2 t j))
    (fun t k => project_contraction f (fun i j => A i j k) (fun i j => V i j k)
      (fun i => (x t i).val) (fun j => (y t j).val) (fun i j => eq i j k) (h3 t k)) i j k
  apply hf
  change f (A i j k) = 0
  rw [eq,hzero,Int.cast_zero]

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3_H2_R1
