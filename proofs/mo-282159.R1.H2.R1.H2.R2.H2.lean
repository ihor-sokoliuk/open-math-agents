import OMAReductions.R_mo_282159_R1_H2_R1_H2_R2

/-!
Credit: @ihor-sokoliuk. The divided difference factors into three terms.
The first and last terms together contribute four bits by a calculation
modulo eight, independent of the precision of the input.
-/

namespace OMA.PrecisionOdd

set_option maxHeartbeats 1200000 in
lemma residues :
    ∀ i : Fin 8, i.val%4 = 1 → ∀ d : Fin 8, d.val%2 = 1 →
    ∀ x z : Fin 8, x.val%2 = z.val%2 →
      let a := fun u : ℕ => u * (u + i.val + d.val)
      let b := fun u : ℕ => a u * (a u + i.val*(i.val+1+d.val))
      let s := x.val+z.val+i.val+d.val
      let t := b x.val+b z.val+i.val^2*(i.val+1)*(i.val+2+d.val)
      2 ∣ s ∧ 4 ∣ t ∧ (4 ∣ s ∨ 8 ∣ t) := by
  decide

lemma four_bits (i d x z : ℕ) (hi : i%4 = 1) (hd : d%2 = 1) (par : x ≡ z [MOD 2]) :
    let a := fun u : ℕ => u * (u + i + d)
    let b := fun u : ℕ => a u * (a u + i*(i+1+d))
    let s := x+z+i+d
    let t := b x+b z+i^2*(i+1)*(i+2+d)
    16 ∣ s*t := by
  intro a b s t
  let a' := fun u : ℕ => u * (u + i%8 + d%8)
  let b' := fun u : ℕ => a' u * (a' u + i%8*(i%8+1+d%8))
  let s' := x%8+z%8+i%8+d%8
  let t' := b' (x%8)+b' (z%8)+(i%8)^2*(i%8+1)*(i%8+2+d%8)
  have h : 2 ∣ s' ∧ 4 ∣ t' ∧ (4 ∣ s' ∨ 8 ∣ t') :=
    residues ⟨i%8, by omega⟩ (by dsimp; omega) ⟨d%8, by omega⟩ (by dsimp; omega)
      ⟨x%8, by omega⟩ ⟨z%8, by omega⟩ (by dsimp; unfold Nat.ModEq at par; omega)
  have ci := Nat.mod_modEq i 8
  have cd := Nat.mod_modEq d 8
  have cs : s' ≡ s [MOD 8] :=
    (((Nat.mod_modEq x 8).add (Nat.mod_modEq z 8)).add ci).add cd
  have cb : ∀ u : ℕ, b' (u%8) ≡ b u [MOD 8] := by
    intro u
    have cu := Nat.mod_modEq u 8
    have ca := cu.mul ((cu.add ci).add cd)
    exact ca.mul (ca.add (ci.mul ((ci.add_right 1).add cd)))
  have ct : t' ≡ t [MOD 8] :=
    ((cb x).add (cb z)).add (((ci.pow 2).mul (ci.add_right 1)).mul ((ci.add_right 2).add cd))
  rcases h with ⟨p,q,r|r⟩
  · exact Nat.mul_dvd_mul ((cs.dvd_iff (by decide : 4 ∣ 8)).mp r)
      ((ct.dvd_iff (by decide : 4 ∣ 8)).mp q)
  · exact Nat.mul_dvd_mul ((cs.dvd_iff (by decide : 2 ∣ 8)).mp p)
      ((ct.dvd_iff (dvd_refl _)).mp r)

end OMA.PrecisionOdd

theorem OMA.solution : OMA.R_mo_282159_R1_H2_R1_H2_R2.H2 := by
  intro i d p x z hi hd hp hx a b f
  have h := OMA.PrecisionOdd.four_bits i d x z hi hd (hx.of_dvd hp)
  let s := x+z+i+d
  let t := b x+b z+i^2*(i+1)*(i+2+d)
  let u := a x+a z+i*(i+1+d)
  have hl : (16 : ℤ) ∣ (↑(s*t) : ℤ) := by exact_mod_cast (show 16 ∣ s*t from h)
  have hr := Nat.modEq_iff_dvd.mp hx
  rw [Nat.modEq_iff_dvd]
  push_cast
  have e : (f z : ℤ) - f x = (↑(s*t) : ℤ) * ((z : ℤ)-x) * u := by
    unfold f s t u b a
    push_cast
    ring
  rw [e]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hl hr) _

