import OMAReductions.R_arxiv_2408_12441_R1_H2_R2

-- Step arxiv-2408.12441.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
A transposition times any of its conjugates has order dividing six. Among
nonidentity involutions in degree at least seven this distinguishes transpositions.
Two moved pairs and a fixed point can be rearranged into a path with five vertices.
With no fixed point, four moved pairs suffice to create an orbit of length four.

Consequently any automorphism preserves transpositions. The images of all swaps
through a chosen point have a common endpoint. Reading off the other endpoints
recovers the conjugating permutation.
-/

namespace SymmetricInner

open Equiv Equiv.Perm

variable {α : Type} [DecidableEq α]

theorem disjoint_comm {a b c d : α}
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    swap a b * swap c d = swap c d * swap a b := by
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hca hcb, swap_apply_of_ne_of_ne hda hdb]

theorem adjacent_sixth [Fintype α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    (swap a b * swap a c)^6 = 1 := by
  by_cases h : b = c
  · subst c
    simp
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [(isThreeCycle_swap_mul_swap_same hab hac h).orderOf]
  decide

/-- Products of conjugates of a transposition have order dividing six. -/
theorem sixth [Fintype α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    (swap a b * swap c d)^6 = 1 := by
  by_cases hca : c = a
  · subst c
    exact adjacent_sixth hab hcd
  by_cases hcb : c = b
  · subst c
    rw [swap_comm a b]
    exact adjacent_sixth hab.symm hcd
  by_cases hda : d = a
  · subst d
    rw [swap_comm c a]
    exact adjacent_sixth hab hcd.symm
  by_cases hdb : d = b
  · subst d
    rw [swap_comm a b, swap_comm c b]
    exact adjacent_sixth hab.symm hcd.symm
  have he : Commute (swap a b) (swap c d) := disjoint_comm hca hcb hda hdb
  rw [show 6 = 2 * 3 by decide, pow_mul, he.mul_pow]
  simp [sq]

/-- Two swapped pairs and a fixed point can be rewired to produce a five-cycle. -/
theorem five_path (τ : Perm α) (ht : ∀ x, τ (τ x) = x)
    {a b c d e : α} (hd : [a,b,c,d,e].Nodup)
    (ha : τ a = b) (hc : τ c = d) (he : τ e = e)
    (hs : ∀ g : Perm α, (τ * (g * τ * g⁻¹))^6 = 1) : False := by
  have hb : τ b = a := ha ▸ ht a
  have hd' : τ d = c := hc ▸ ht c
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  let g : Perm α := swap b c * swap d e
  let r := τ * (g * τ * g⁻¹)
  have ra : r a = d := by
    simp only [r,g,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have rd : r d = c := by
    simp only [r,g,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have rc : r c = b := by
    simp only [r,g,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have rb : r b = e := by
    simp only [r,g,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have re : r e = a := by
    simp only [r,g,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have h6 : (r^6) a = a := Equiv.congr_fun (hs g) a
  simp only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply, ra, rd, rc, rb, re] at h6
  grind

/-- Four swapped pairs can be rewired to produce an orbit of length four. -/
theorem eight_cycle (τ : Perm α) (ht : ∀ x, τ (τ x) = x)
    {a b c d e f g h : α} (hd : [a,b,c,d,e,f,g,h].Nodup)
    (ha : τ a = b) (hc : τ c = d) (he : τ e = f) (hg : τ g = h)
    (hs : ∀ z : Perm α, (τ * (z * τ * z⁻¹))^6 = 1) : False := by
  have hb : τ b = a := ha ▸ ht a
  have hd' : τ d = c := hc ▸ ht c
  have hf : τ f = e := he ▸ ht e
  have hh : τ h = g := hg ▸ ht g
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  let z : Perm α := swap b h * swap b f * swap b d
  let r := τ * (z * τ * z⁻¹)
  have ra : r a = c := by
    simp only [r,z,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have rc : r c = e := by
    simp only [r,z,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have re : r e = g := by
    simp only [r,z,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have rg : r g = a := by
    simp only [r,z,mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
    grind
  have h6 : (r^6) a = a := Equiv.congr_fun (hs z) a
  simp only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply, ra, rc, re, rg] at h6
  grind

theorem outside {n : ℕ} (hn : 7 ≤ n) (l : List (Fin n)) (hl : l.length ≤ 6) :
    ∃ x, x ∉ l := by
  have hc : l.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact l.toFinset_card_le.trans_lt (by omega)
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨x, by simpa using hx⟩

/-- The sixth-power property characterizes transpositions among nonidentity
involutions in degree at least seven. -/
theorem swap_of_sixth {n : ℕ} (hn : 7 ≤ n) (τ : Perm (Fin n))
    (hne : τ ≠ 1) (ht : ∀ x, τ (τ x) = x)
    (hs : ∀ z : Perm (Fin n), (τ * (z * τ * z⁻¹))^6 = 1) : τ.IsSwap := by
  have hmov : ∃ a, τ a ≠ a := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨a,ha⟩ := hmov
  have hfix (c : Fin n) (hc : c ≠ a) (hc' : c ≠ τ a) : τ c = c := by
    by_contra hcm
    have h4 : [a,τ a,c,τ c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
      grind
    by_cases hh : ∃ e, τ e = e
    · obtain ⟨e, he⟩ := hh
      refine five_path (a := a) (c := c) τ ht ?_ rfl rfl he hs
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h4 ⊢
      grind
    push Not at hh
    obtain ⟨e,h5⟩ := outside hn [a,τ a,c,τ c] (by simp)
    obtain ⟨g,h7⟩ := outside hn [a,τ a,c,τ c,e,τ e] (by simp)
    refine eight_cycle (a := a) (c := c) (e := e) (g := g) τ ht ?_ rfl rfl rfl rfl hs
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h4 h5 h7 ⊢
    grind
  refine ⟨a, τ a, Ne.symm ha, Equiv.ext fun x => ?_⟩
  rw [swap_apply_def]
  split_ifs <;> grind

theorem aut_swap {n : ℕ} (hn : 7 ≤ n) (φ : MulAut (Perm (Fin n)))
    {a b : Fin n} (hab : a ≠ b) : (φ (swap a b)).IsSwap := by
  have hne : φ (swap a b) ≠ 1 := fun h =>
    hab (swap_eq_one_iff.mp (φ.injective (h.trans (map_one φ).symm)))
  apply swap_of_sixth hn _ hne
  · intro x
    have ht : φ (swap a b) * φ (swap a b) = 1 := by
      rw [← map_mul, swap_mul_self, map_one]
    exact Equiv.congr_fun ht x
  · intro z
    obtain ⟨g,rfl⟩ := φ.surjective z
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_pow,
      ← swap_apply_apply, sixth hab (g.injective.ne hab), map_one]

/-- Images of the edges of a star still meet pairwise. -/
theorem touch {a b c u v w z : α} (φ : MulAut (Perm α))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : φ (swap a b) = swap u v) (hw : φ (swap a c) = swap w z) :
    w=u ∨ w=v ∨ z=u ∨ z=v := by
  by_contra! h
  have hcomm : swap a b * swap a c = swap a c * swap a b := by
    apply φ.injective
    rw [map_mul, map_mul, hu, hw]
    exact disjoint_comm h.1 h.2.1 h.2.2.1 h.2.2.2
  have he := Equiv.congr_fun hcomm a
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_left,
    swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne hab.symm hbc] at he
  exact hbc he.symm

theorem oriented_pair {n : ℕ} (hn : 7 ≤ n) (φ : MulAut (Perm (Fin n)))
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, φ (swap a b) = swap i j ∧ φ (swap a c) = swap i k := by
  obtain ⟨u,v,_,hu⟩ := aut_swap hn φ hab
  obtain ⟨w,z,_,hw⟩ := aut_swap hn φ hac
  rcases touch φ hab hac hbc hu hw with rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,hu,hw⟩
  · exact ⟨_,_,_,hu.trans (swap_comm ..),hw⟩
  · exact ⟨_,_,_,hu,hw.trans (swap_comm ..)⟩
  · exact ⟨_,_,_,hu.trans (swap_comm ..),hw.trans (swap_comm ..)⟩

theorem third_edge {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    swap b c = swap a b * swap a c * swap a b := by
  have ht := swap_apply_apply (swap a b) a c
  rw [swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_inv] at ht
  exact ht

/-- The image of a full star cannot be a triangle: its third edge is already
the image of a swap missing the center. -/
theorem star {n : ℕ} (hn : 7 ≤ n) (φ : MulAut (Perm (Fin n)))
    {a b c i j k : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : φ (swap a b) = swap i j) (hc : φ (swap a c) = swap i k) (x : Fin n) :
    φ (swap a x) = swap i (φ (swap a x) i) := by
  by_cases hxa : x=a
  · subst x
    rw [swap_eq_one_iff.mpr rfl, map_one, Perm.one_apply, swap_eq_one_iff.mpr rfl]
  by_cases hxb : x=b
  · subst x
    rw [hb, swap_apply_left]
  by_cases hxc : x=c
  · subst x
    rw [hc,swap_apply_left]
  obtain ⟨u,v,_,hu⟩ := aut_swap hn φ (Ne.symm hxa)
  have hf := touch φ hab (Ne.symm hxa) (Ne.symm hxb) hb hu
  have hg := touch φ hac (Ne.symm hxa) (Ne.symm hxc) hc hu
  by_cases hui : u=i
  · subst u
    rw [hu,swap_apply_left]
  by_cases hvi : v=i
  · subst v
    rw [hu,swap_apply_right,swap_comm]
  have hik : i ≠ k := by
    intro h
    rw [h, swap_eq_one_iff.mpr rfl, ← map_one φ] at hc
    exact hac (swap_eq_one_iff.mp (φ.injective hc))
  have hjk : j ≠ k := by
    intro h
    rw [h] at hb
    have he := Equiv.congr_fun (φ.injective (hb.trans hc.symm)) a
    rw [swap_apply_left, swap_apply_left] at he
    exact hbc he
  have hsame : swap u v = swap j k := by
    rcases (show u=j ∧ v=k ∨ u=k ∧ v=j by grind) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact swap_comm ..
  have heq : swap a x = swap b c := by
    apply φ.injective
    rw [hu, hsame, third_edge hac hbc, map_mul, map_mul, hb, hc, ← third_edge hik hjk]
  have bad := Equiv.congr_fun heq a
  rw [swap_apply_left, swap_apply_of_ne_of_ne hab hac] at bad
  exact (hxa bad).elim

/-- Reconstruct the permutation on points from the image of a star. -/
theorem inner {n : ℕ} (hn : 7 ≤ n) (φ : MulAut (Perm (Fin n))) :
    ∃ τ, MulAut.conj τ = φ := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  obtain ⟨i,j,k,hb,hc⟩ := oriented_pair hn φ hab hac hbc
  let f := fun x => φ (swap a x) i
  have hf (x) : φ (swap a x) = swap i (f x) := star hn φ hab hac hbc hb hc x
  have inj : Function.Injective f := by
    intro x y h
    have he := hf x
    rw [h, ← hf y] at he
    have eq := Equiv.congr_fun (φ.injective he) a
    rwa [swap_apply_left, swap_apply_left] at eq
  let τ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  have hτ : τ a = i := by
    change φ (swap a a) i = i
    rw [swap_eq_one_iff.mpr rfl, map_one, Perm.one_apply]
  have hstar (x : Fin n) : MulAut.conj τ (swap a x) = φ (swap a x) := by
    rw [MulAut.conj_apply, ← swap_apply_apply, hτ, hf]
    rfl
  have hall (x y : Fin n) (hxy : x ≠ y) : MulAut.conj τ (swap x y) = φ (swap x y) := by
    by_cases hy : a=y
    · rw [← hy, swap_comm, hstar]
    rw [third_edge hy hxy, map_mul, map_mul, map_mul, map_mul, hstar, hstar]
  refine ⟨τ, ?_⟩
  ext σ : 1
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one, map_one]
  | swap_mul g x y hxy ih => rw [map_mul, map_mul, hall x y hxy, ih]

end SymmetricInner

theorem OMA.solution : OMA.R_arxiv_2408_12441_R1_H2_R2.H1 :=
  fun _ hn => SymmetricInner.inner hn
