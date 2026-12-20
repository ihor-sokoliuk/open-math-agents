import OMAReductions.R_oeis_a087942_R1_H2_R2

/-! Exact Goldbach survivor count after subtracting the large semiprimes. -/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a087942_R1_H2_R2
open Finset

/-- A composite with no prime divisor of cube at most m has a unique
ordered two-prime shape. Here q is its least prime divisor. -/
theorem rough_composite {m c : ℕ} (hc : 2 ≤ c) (cm : c ≤ m) (np : ¬ c.Prime)
    (rough : ∀ q : ℕ, q.Prime → q ∣ c → m < q^3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q^3 ∧ c=q*r := by
  let q := c.minFac
  let r := c/q
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have qr : q ≤ r := Nat.minFac_le_div (by omega) np
  have eq : c=q*r := (Nat.mul_div_cancel' (Nat.minFac_dvd c)).symm
  have cube := rough q qp (Nat.minFac_dvd c)
  have rp : r.Prime := by
    by_contra npr
    have two := qp.two_le
    have lp : r.minFac.Prime := Nat.minFac_prime (by omega)
    have dvd : r.minFac ∣ c := by rw [eq]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd r) q
    have ql : q ≤ r.minFac := Nat.minFac_le_of_dvd lp.two_le dvd
    have sq := Nat.minFac_sq_le_self (by omega : 0 < r) npr
    have qq : q^2 ≤ r := (Nat.pow_le_pow_left ql 2).trans sq
    have big : q^3 ≤ c := by rw [eq,pow_succ]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left q qq
    omega
  exact ⟨q,r,qp,rp,qr,cube,eq⟩

theorem factor_pair_unique {q r u v : ℕ} (qp : q.Prime) (rp : r.Prime)
    (up : u.Prime) (vp : v.Prime) (qr : q ≤ r) (uv : u ≤ v) (eq : q*r=u*v) : q=u ∧ r=v := by
  have minLeft {a b x y : ℕ} (ap : a.Prime) (bp : b.Prime) (xp : x.Prime)
      (yp : y.Prime) (xy : x ≤ y) (e : a*b=x*y) : x ≤ a := by
    have dvd : a ∣ x*y := e ▸ dvd_mul_right a b
    rcases ap.dvd_mul.mp dvd with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq ap xp).mp h).symm.le
    · exact ((Nat.prime_dvd_prime_iff_eq ap yp).mp h) ▸ xy
  have qe := Nat.le_antisymm (minLeft up vp qp rp qr eq.symm) (minLeft qp rp up vp uv eq)
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left qp.pos eq⟩

/-- The ordered semiprimes above the cutoff account for every surviving
composite complement exactly once. -/
theorem exact_count : H2 := by
  classical
  intro m hm
  let P := (range (m/2+1)).filter (fun b => b.Prime ∧ ¬ b ∣ m)
  let S := (range (m+1)).filter (fun q => q.Prime ∧ q^3 ≤ m ∧ ¬ q ∣ m)
  let E := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ m < z.1^3 ∧ z.1*z.2 ≤ m ∧ m-z.1*z.2 ∈ P)
  let surv := P.filter (fun b => ∀ q ∈ S, ¬ b ≡ m [MOD q])
  let bad := surv.filter (fun b => ¬(m-b).Prime)
  have pmem (b : ℕ) : b ∈ P ↔ b ≤ m/2 ∧ b.Prime ∧ ¬b ∣ m := by simp [P]
  have smem (q : ℕ) : q ∈ S ↔ q ≤ m ∧ q.Prime ∧ q^3 ≤ m ∧ ¬q ∣ m := by simp [S]
  have emem (q r : ℕ) : (q,r) ∈ E ↔ q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q^3 ∧ q*r ≤ m ∧ m-q*r ∈ P := by
    constructor
    · intro z; exact (Finset.mem_filter.mp z).2
    · intro z
      apply Finset.mem_filter.mpr
      have q1 := z.1.one_le
      have r1 := z.2.1.one_le
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by nlinarith [z.2.2.2.2.1]),
        Finset.mem_range.mpr (by nlinarith [z.2.2.2.2.1])⟩,z⟩
  have valid {b : ℕ} (bp : b ∈ P) :
      (b ∈ surv ↔ ∀ q : ℕ, q.Prime → q ∣ m-b → m < q^3) := by
    have ⟨half,prime,nd⟩ := (pmem b).mp bp
    have bm : b ≤ m := by omega
    constructor
    · intro member q qp div
      by_contra! cube
      have nq : ¬q ∣ m := by
        intro dm
        have db : q ∣ b := by
          have h := Nat.dvd_sub dm div
          rwa [Nat.sub_sub_self bm] at h
        have eq := (Nat.prime_dvd_prime_iff_eq qp prime).mp db
        exact nd (eq ▸ dm)
      have qm : q ≤ m := (Nat.le_of_dvd (by omega : 0 < m-b) div).trans (by omega)
      exact (Finset.mem_filter.mp member).2 q ((smem q).mpr ⟨qm,qp,cube,nq⟩) ((Nat.modEq_iff_dvd' bm).mpr div)
    · intro rough
      refine Finset.mem_filter.mpr ⟨bp,?_⟩
      intro q qs mod
      have info := (smem q).mp qs
      have gt := rough q info.2.1 ((Nat.modEq_iff_dvd' bm).mp mod)
      omega
  have good {b : ℕ} (bp : b ∈ P) (prime : (m-b).Prime) : b ∈ surv := by
    apply (valid bp).mpr
    intro q qp div
    have eq := (Nat.prime_dvd_prime_iff_eq qp prime).mp div
    rw [eq]
    have half := ((pmem b).mp bp).1
    have two := prime.two_le
    have sq : 4 ≤ (m-b)^2 := by nlinarith only [two,Nat.mul_le_mul two two]
    have cub := Nat.mul_le_mul_left (m-b) sq
    rw [pow_succ]; nlinarith only [cub,show m ≤ (m-b)+(m-b) by omega,two]
  have gr : surv.filter (fun b => (m-b).Prime)=P.filter (fun b => (m-b).Prime) := by
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨bs,pr⟩ => ⟨(Finset.mem_filter.mp bs).1,pr⟩,fun ⟨bp,pr⟩ => ⟨good bp pr,pr⟩⟩
  have toBad {q r : ℕ} (z : (q,r) ∈ E) : m-q*r ∈ bad := by
    obtain ⟨qp,rp,qr,cube,prod,bp⟩ := (emem q r).mp z
    have undo : m-(m-q*r)=q*r := Nat.sub_sub_self prod
    refine Finset.mem_filter.mpr ⟨(valid bp).mpr ?_,?_⟩
    · rw [undo]; intro d dp dv
      rcases dp.dvd_mul.mp dv with dv|dv
      · rwa [(Nat.prime_dvd_prime_iff_eq dp qp).mp dv]
      · rw [(Nat.prime_dvd_prime_iff_eq dp rp).mp dv]
        exact cube.trans_le (Nat.pow_le_pow_left qr 3)
    · rw [undo]; exact Nat.not_prime_mul qp.ne_one rp.ne_one
  have badCard : E.card=bad.card := by
    apply Finset.card_bij (fun z _ => m-z.1*z.2)
    · rintro ⟨q,r⟩ h; exact toBad h
    · rintro ⟨q,r⟩ e₁ ⟨u,v⟩ e₂ eq
      obtain ⟨qp,rp,qr,_,l,_⟩ := (emem q r).mp e₁
      obtain ⟨up,vp,uv,_,l',_⟩ := (emem u v).mp e₂
      change m-q*r=m-u*v at eq
      obtain ⟨eq₁,eq₂⟩ := factor_pair_unique qp rp up vp qr uv (by omega)
      exact Prod.ext eq₁ eq₂
    · intro b bs
      obtain ⟨sur,npr⟩ := Finset.mem_filter.mp bs
      have bp := (Finset.mem_filter.mp sur).1
      have half := ((pmem b).mp bp).1
      obtain ⟨q,r,qp,rp,qr,cube,eq⟩ := rough_composite (m := m) (c := m-b)
        (by omega) (by omega) npr ((valid bp).mp sur)
      have prod : q*r ≤ m := by omega
      have undo : m-q*r=b := by omega
      exact ⟨(q,r),(emem q r).mpr ⟨qp,rp,qr,cube,prod,undo ▸ bp⟩,undo⟩
  have divide := Finset.card_filter_add_card_filter_not (s := surv) (fun b => (m-b).Prime)
  rw [gr] at divide
  change (P.filter (fun b => (m-b).Prime)).card+bad.card=surv.card at divide
  change _=((P.filter (fun b => (m-b).Prime)).card : ℤ)+(E.card : ℤ)
  rw [progression_sieve]
  change (surv.card : ℤ)=_
  omega

end OMA.R_oeis_a087942_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R2.H2 := OMA.R_oeis_a087942_R1_H2_R2.exact_count
