import OMAReductions.R_mo_411943_R1_H1_R1

/-!
# Sampling high moments at dyadic heights without a zero-count input

A sample of at most 4ⁿ points and a moment of order n+1 give a bounded
loss after taking a root. Dividing logarithms by n log 2 yields an exact
worst-case error 2/(n+1), attained on constant observables. The resulting
dyadic estimates are equivalent to the uniform pointwise bound over all
real heights. A separate sampling lemma permits every finite sample with
the sharp cardinality multiplier max(1, |S|/4ⁿ).

All distributional information about reciprocal zeta derivatives remains
in the open child. Assumptions and the exponent follow @green1052's R1
of the @romechenko formalization of MathOverflow question 411943.
-/
namespace OMA.R_mo_411943_R1_H1_R1

open Finset

theorem max_sandwich {α : Type*} (S : Finset α) (f : α→ℝ) {a : α} {k : ℕ}
    (ha : a∈S) (nn : ∀ x∈S,0≤f x) (top : ∀ x∈S,f x≤f a) :
    (f a)^k ≤ ∑ x∈S,(f x)^k ∧ (∑ x∈S,(f x)^k) ≤ S.card*(f a)^k := by
  constructor
  · exact single_le_sum (f := fun x => (f x)^k) (fun x hx => pow_nonneg (nn x hx) k) ha
  · calc
      _ ≤ ∑ _x∈S,(f a)^k := sum_le_sum (fun x hx => pow_le_pow_left₀ (nn x hx) (top x hx) _)
      _ = _ := by simp

theorem markov {α : Type*} (S : Finset α) (f : α→ℝ) (k : ℕ) {t : ℝ}
    (ht : 0≤t) (nn : ∀ x∈S,0≤f x) :
    (((S.filter (fun x => t≤f x)).card:ℕ):ℝ)*t^k ≤ ∑ x∈S,(f x)^k := by
  let A := S.filter (fun x => t≤f x)
  calc
    _ = ∑ _x∈A,t^k := by simp [A]
    _ ≤ ∑ x∈A,(f x)^k := sum_le_sum (fun x hx => pow_le_pow_left₀ ht (mem_filter.mp hx).2 _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x hx _ => pow_nonneg (nn x hx) k)

theorem scale_cap {α : Type*} {n : ℕ} {S : Finset α} {f : α→ℝ} {A : ℝ}
    (card : S.card≤4^n) (nn : ∀ x∈S,0≤f x) (bound : ∀ x∈S,f x≤A)
    (apos : 0≤A) : (∑ x∈S,(f x)^(n+1))≤(4*A)^(n+1) := by
  have cd : (S.card:ℝ)≤(4:ℝ)^(n+1) := by
    exact_mod_cast card.trans (Nat.pow_le_pow_right (by decide : 0<4) (Nat.le_succ n))
  calc
    _ ≤ ∑ _x∈S,A^(n+1) := sum_le_sum (fun x hx => pow_le_pow_left₀ (nn x hx) (bound x hx) _)
    _ = (S.card:ℝ)*A^(n+1) := by simp
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right cd (pow_nonneg apos _)

theorem finite_log_loss {α : Type*} (S : Finset α) (f : α→ℝ) {a : α} {n k : ℕ}
    (n0 : 0<n) (k0 : 0<k) (card : S.card≤4^n) (ha : a∈S)
    (nn : ∀ x∈S,0≤f x) (pos : 0<f a) (top : ∀ x∈S,f x≤f a) :
    let scale := (n:ℝ)*Real.log 2
    let delta := Real.log (∑ x∈S,(f x)^k)/((k:ℝ)*scale)-Real.log (f a)/scale
    0≤delta ∧ delta≤2/(k:ℝ) := by
  dsimp only
  let M := ∑ x∈S,(f x)^k
  have h := max_sandwich S f (k := k) ha nn top
  have mpos : 0<M := lt_of_lt_of_le (pow_pos pos k) h.1
  have cR : (S.card:ℝ)≤(4:ℝ)^n := by exact_mod_cast card
  have hi : M≤(4:ℝ)^n*(f a)^k := h.2.trans (mul_le_mul_of_nonneg_right cR (pow_nonneg pos.le _))
  have loL := Real.log_le_log (pow_pos pos k) h.1
  have hiL := Real.log_le_log mpos hi
  change Real.log ((f a)^k)≤Real.log M at loL
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hiL
  rw [Real.log_pow] at loL
  have lf : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [lf] at hiL
  have ln : 0<Real.log 2 := Real.log_pos (by norm_num)
  have nR : 0<(n:ℝ) := by exact_mod_cast n0
  have kR : 0<(k:ℝ) := by exact_mod_cast k0
  let Q := (n:ℝ)*Real.log 2
  have qpos : 0<Q := mul_pos nR ln
  change 0≤Real.log M/((k:ℝ)*Q)-Real.log (f a)/Q ∧
    Real.log M/((k:ℝ)*Q)-Real.log (f a)/Q≤2/(k:ℝ)
  have cap : Real.log M≤(k:ℝ)*Real.log (f a)+2*Q := by dsimp [Q];linarith only [hiL]
  constructor
  · field_simp [qpos,kR];linarith only [loL]
  · field_simp [qpos,kR];linarith only [cap]

theorem sharp_loss {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    Real.log (∑ _x : Fin (4^n),(1:ℝ)^k)/((k:ℝ)*((n:ℝ)*Real.log 2))=2/(k:ℝ) := by
  simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_pow,show Real.log 4=2*Real.log 2 by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num]
  have ln : 0<Real.log 2 := Real.log_pos (by norm_num)
  have nR : 0<(n:ℝ) := by exact_mod_cast hn
  have kR : 0<(k:ℝ) := by exact_mod_cast hk
  field_simp

open Finset

theorem dense_subsample {α : Type*} (g : α→ℝ) {K : ℕ} (kp : 0<K) (S : Finset α)
    (le : K≤S.card) : ∃ T ⊆ S, T.card=K ∧
      (∑ x∈S,g x)/(S.card:ℝ) ≤ (∑ x∈T,g x)/(T.card:ℝ) := by
  classical
  revert le
  refine Finset.strongInductionOn S ?_
  intro S ih le
  by_cases eqn : S.card=K
  · exact ⟨S,Subset.rfl,eqn,le_rfl⟩
  have cn : 0<S.card := by omega
  obtain ⟨x,hx,minimum⟩ := S.exists_min_image g (card_pos.mp cn)
  let V := S.erase x
  have dc : V.card+1=S.card := card_erase_add_one hx
  have non : 0<V.card := by omega
  have small : V ⊂ S := erase_ssubset hx
  obtain ⟨T,sub,card,avg⟩ := ih V small (by omega : K≤V.card)
  refine ⟨T,sub.trans (erase_subset ..),card,le_trans ?_ avg⟩
  have sumEq : (∑ y∈V,g y)+g x=∑ y∈S,g y := sum_erase_add S g hx
  have minSum : (S.card:ℝ)*g x ≤ ∑ y∈S,g y := calc
    _ = ∑ _y∈S,g x := by simp
    _ ≤ _ := sum_le_sum fun y hy => minimum y hy
  have posS : 0<(S.card:ℝ) := by exact_mod_cast cn
  have posV : 0<(V.card:ℝ) := by exact_mod_cast non
  have dcR : (V.card:ℝ)+1=S.card := by exact_mod_cast dc
  apply (div_le_div_iff₀ posS posV).mpr
  rw [← dcR] at minSum ⊢
  rw [← sumEq] at minSum ⊢
  nlinarith only [minSum]

theorem all_samples_iff {α : Type*} (Z : Set α) (g : α→ℝ) {K : ℕ} (kp : 0<K) (B : ℝ) :
    (∀ S : Finset α,(∀ x∈S,x∈Z) → S.card≤K → (∑ x∈S,g x)≤B) ↔
    (∀ S : Finset α,(∀ x∈S,x∈Z) →
      (∑ x∈S,g x) ≤ max 1 ((S.card:ℝ)/(K:ℝ))*B) := by
  have posK : 0<(K:ℝ) := by exact_mod_cast kp
  constructor
  · intro capped S members
    by_cases low : S.card≤K
    · have ratio : (S.card:ℝ)/(K:ℝ)≤1 := (div_le_one posK).mpr (by exact_mod_cast low)
      simpa only [max_eq_left ratio,one_mul] using capped S members low
    · have large : K≤S.card := by omega
      obtain ⟨T,sub,card,avg⟩ := dense_subsample g kp S large
      have hT := capped T (fun x hx => members x (sub hx)) card.le
      rw [card] at avg
      have ps : 0<(S.card:ℝ) := by exact_mod_cast (show 0<S.card by omega)
      have ratio : 1≤(S.card:ℝ)/(K:ℝ) := (one_le_div posK).mpr (by exact_mod_cast large)
      rw [max_eq_right ratio]
      have upper := avg.trans (div_le_div_of_nonneg_right hT posK.le)
      have mul := (div_le_iff₀ ps).mp upper
      calc
        _ ≤ (B/(K:ℝ))*(S.card:ℝ) := mul
        _ = _ := by ring
  · intro full S members low
    have ratio : (S.card:ℝ)/(K:ℝ)≤1 := (div_le_one posK).mpr (by exact_mod_cast low)
    simpa only [max_eq_left ratio,one_mul] using full S members

open Finset OMA.S_mo_411943

theorem absorb {T c a δ : ℝ} (tp : 0<T) (cp : 0≤c) (dp : 0<δ)
    (room : c^(δ⁻¹)≤T) : c*T^a ≤ T^(a+δ) := by
  have hc : c≤T^δ := (Real.rpow_inv_le_iff_of_pos cp tp.le dp).mp room
  rw [Real.rpow_add tp,mul_comm c]
  exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg tp.le _)

theorem dyadic_equivalence : H2 := by
  intro Z f mono nn
  constructor
  · intro point ε ep
    let δ := ε/2
    let a := 1/3+δ
    have dp : 0<δ := by dsimp [δ];linarith
    have exps : a+δ=1/3+ε := by dsimp [a,δ];ring
    obtain ⟨T₀,t1,all⟩ := point δ dp
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max T₀ ((4:ℝ)^(δ⁻¹))) (by norm_num : (1:ℝ)<2)
    refine ⟨N,?_⟩
    intro n hn S card members
    let D := (2:ℝ)^n
    have dpow : 0<D := by dsimp [D];positivity
    have grow : (2:ℝ)^N≤D := pow_le_pow_right₀ (by norm_num) hn
    have height : T₀≤D := (le_max_left ..).trans (hN.le.trans grow)
    have room : (4:ℝ)^(δ⁻¹)≤D := (le_max_right ..).trans (hN.le.trans grow)
    have localCap := scale_cap (A := D^a) card (fun x _ => nn x)
      (fun x hx => all D height x (members x hx)) (Real.rpow_nonneg dpow.le _)
    have margin := absorb (a := a) dpow (by norm_num : (0:ℝ)≤4) dp room
    rw [exps] at margin
    exact localCap.trans (pow_le_pow_left₀ (by positivity) margin _)
  · intro moments ε ep
    let δ := ε/2
    let a := 1/3+δ
    have dp : 0<δ := by dsimp [δ];linarith
    have ap : 0≤a := by dsimp [a];linarith
    have exps : a+δ=1/3+ε := by dsimp [a,δ];ring
    obtain ⟨N,bound⟩ := moments δ dp
    let T₀ := max ((2:ℝ)^N) (((2:ℝ)^a)^(δ⁻¹))
    have t1 : 1≤T₀ := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans (le_max_left ..)
    refine ⟨T₀,t1,?_⟩
    intro T hT z hz
    have ht := t1.trans hT
    have tp : 0<T := by linarith
    obtain ⟨j,lo,hi⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<2)
    have cutoff : (2:ℝ)^N≤T := (le_max_left ..).trans hT
    have nj : N≤j+1 := by
      by_contra! contra
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) contra.le
      linarith only [this,cutoff,hi]
    have card : ({z} : Finset ℂ).card≤4^(j+1) := by
      rw [card_singleton]
      exact one_le_pow₀ (by decide : (1:ℕ)≤4)
    have single := bound (j+1) nj {z} card (by
      intro y hy
      rw [mem_singleton.mp hy]
      exact mono hi.le hz)
    simp only [sum_singleton] at single
    let D := (2:ℝ)^(j+1)
    have dpos : 0<D := by dsimp [D];positivity
    have base : f z≤D^a := by
      by_contra! h
      have strict := pow_lt_pow_left₀ h (Real.rpow_nonneg dpos.le a) (show j+1+1≠0 by omega)
      exact (not_le_of_gt strict) single
    have dupper : D≤2*T := by dsimp [D];rw [pow_succ];linarith only [lo]
    have room : ((2:ℝ)^a)^(δ⁻¹)≤T := (le_max_right ..).trans hT
    calc f z ≤ D^a := base
         _ ≤ (2*T)^a := Real.rpow_le_rpow dpos.le dupper ap
         _ = (2:ℝ)^a*T^a := Real.mul_rpow (by norm_num) tp.le
         _ ≤ T^(a+δ) := absorb tp (by positivity) dp room
         _ = _ := by rw [exps]

theorem residual_iff : H1 ↔ OMA.R_mo_411943_R1.H1 := by
  refine ⟨fun h => main h dyadic_equivalence,?_⟩
  intro orig rh simple
  let Z := fun T : ℝ => {ρ : ℂ | IsZeroUpTo T ρ}
  have mono : Monotone Z := by
    rintro s t st ρ ⟨a,b,c,d,zero⟩
    exact ⟨a,b,c,d.trans st,zero⟩
  exact (dyadic_equivalence Z inverseDerivative mono
    (fun ρ => by unfold inverseDerivative;positivity)).mp (orig rh simple)

open Finset OMA.S_mo_411943

theorem uncapped_iff : H1 ↔
    (RiemannHypothesis →
    (∀ ρ : ℂ, IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
    ∀ ε : ℝ,0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset ℂ,
      (∀ ρ∈S,IsZeroUpTo ((2:ℝ)^n) ρ) →
      (∑ ρ∈S,(inverseDerivative ρ)^(n+1)) ≤
        max 1 ((S.card:ℝ)/(4:ℝ)^n)*((((2:ℝ)^n)^(1/3+ε))^(n+1))) := by
  constructor
  · intro capped rh simple ε ep
    obtain ⟨N,est⟩ := capped rh simple ε ep
    refine ⟨N,?_⟩
    intro n hn
    let Z := {ρ : ℂ | IsZeroUpTo ((2:ℝ)^n) ρ}
    have h := (all_samples_iff Z (fun ρ => (inverseDerivative ρ)^(n+1))
      (show 0<(4:ℕ)^n by positivity) _).mp (fun S members cd => est n hn S cd members)
    intro S members
    have c : (((4:ℕ)^n:ℕ):ℝ)=(4:ℝ)^n := by norm_cast
    have z := h S members
    rw [c] at z
    exact z
  · intro full rh simple ε ep
    obtain ⟨N,est⟩ := full rh simple ε ep
    refine ⟨N,?_⟩
    intro n hn S cd members
    have posCap : 0<(4:ℝ)^n := by positivity
    have ratio : (S.card:ℝ)/(4:ℝ)^n≤1 := (div_le_one posCap).mpr (by exact_mod_cast cd)
    simpa only [max_eq_left ratio,one_mul] using est n hn S members

theorem excessive_moment {α : Type*} {n : ℕ} {S : Finset α} {g : α→ℝ} {A : ℝ}
    (cap : S.card≤4^n) (nn : ∀ x∈S,0≤g x) (ap : 0≤A)
    (large : (4*A)^(n+1)<∑ x∈S,(g x)^(n+1)) : ∃ x∈S, A<g x := by
  by_contra! no
  exact (not_lt_of_ge (scale_cap cap nn no ap)) large

end OMA.R_mo_411943_R1_H1_R1

theorem OMA.solution : OMA.R_mo_411943_R1_H1_R1.H2 := OMA.R_mo_411943_R1_H1_R1.dyadic_equivalence
