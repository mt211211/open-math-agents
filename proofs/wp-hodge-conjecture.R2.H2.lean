import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib

-- Step wp-hodge-conjecture.R2.H2
-- Credit: @mt211211
/- The proof works in every degree r. A single algebraic subvariety of
complex dimension at most r carries all degree-r homology classes of X.
Subdivide until each simplex is small, round the vertices, interpolate
linearly and project back by the nearest-point map on a tube around X.
For each affine r-simplex, polynomial perturbation of the minimization
problem gives integrality over the parameter ring after a scaling. This
bounds the algebraic dimension of its retracted image. A finite union
works because all vertices were rounded into a finite net.
The final application takes r = 2k. -/

namespace HodgeSupport

open OMA.S_wp_hodge_conjecture MvPolynomial Set Metric TopologicalSpace
open scoped Topology

lemma homogeneous_scale {σ : Type} {m : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous m) (z : σ → ℂ) (t : ℂ) :
    eval (t • z) p = t ^ m * eval z p := by
  rw [eval_eq, eval_eq z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd]
  ring

lemma eval_linear {n r m : ℕ} (L : Fin r → Fin (n + 1) → ℂ)
    (p : MvPolynomial (Fin r) ℂ) (hp : p.IsHomogeneous m) :
    ∃ f : MvPolynomial (Fin (n + 1)) ℂ, f.IsHomogeneous m ∧
      ∀ z, eval z f = eval (fun j => ∑ i, L j i * z i) p := by
  let g := fun j => ∑ i, C (L j i) * MvPolynomial.X i
  have hg : ∀ j, (g j).IsHomogeneous 1 := by
    intro j
    exact IsHomogeneous.sum _ _ _ fun i _ =>
      (isHomogeneous_C _ (L j i)).mul (isHomogeneous_X _ i)
  refine ⟨aeval g p, by simpa using hp.aeval g hg, fun z => ?_⟩
  simpa only [aeval_eq_eval, ← aeval_eq_bind₁, g, map_sum, map_mul, eval_C, eval_X]
    using aeval_bind₁ z g p

lemma one_less {n r m : ℕ} (L : Fin (r + 1) → Fin (n + 1) → ℂ)
    (p : MvPolynomial (Fin (r + 1)) ℂ) (hp : p.IsHomogeneous m) (hne : p ≠ 0)
    (hm : 0 < m) :
    ∃ M : Fin r → Fin (n + 1) → ℂ, ∀ z : Fin (n + 1) → ℂ,
      eval (fun j => ∑ i, L j i * z i) p = 0 →
      (∀ j, (∑ i, M j i * z i) = 0) → ∀ j, (∑ i, L j i * z i) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, eval v p ≠ 0 := by
    by_contra! h
    exact hne (hp.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    apply hv
    calc
      _ = eval ((0 : ℂ) • v) p := by rw [zero_smul, show v = 0 from funext h]
      _ = 0 := by rw [homogeneous_scale hp, zero_pow hm.ne', zero_mul]
  refine ⟨fun j i => L (a.succAbove j) i - v (a.succAbove j) / v a * L a i,
    fun z h hz => ?_⟩
  let t := (∑ i, L a i * z i) / v a
  have ht : (fun j => ∑ i, L j i * z i) = t • v := by
    funext j
    change _ = t * v j
    by_cases hja : j = a
    · rw [hja]
      exact (div_mul_cancel₀ _ ha).symm
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hja
    specialize hz i
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hz
    rw [sub_eq_zero.mp hz]
    unfold t
    ring
  rw [ht, homogeneous_scale hp] at h
  have ht0 : t = 0 := eq_zero_of_pow_eq_zero (Or.resolve_right (mul_eq_zero.mp h) hv)
  rw [ht0, zero_smul] at ht
  exact fun j => congrFun ht j

lemma project_away {n k m : ℕ} (hm : 0 < m) (Y : Set (HSpace n))
    (hY : ProjAlg n Y)
    (h : ∀ L : Fin (k + 2) → Fin (n + 1) → ℂ,
      ∃ p : MvPolynomial (Fin (k + 2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
        ∀ z, z ≠ 0 → projPt z ∈ Y → eval (fun j => ∑ i, L j i * z i) p = 0) :
    SmallSupport n k Y := by
  classical
  refine ⟨hY, ?_⟩
  let A := fun r : ℕ => ∃ L : Fin r → Fin (n + 1) → ℂ,
    ∀ z, z ≠ 0 → projPt z ∈ Y → ∃ j, (∑ i, L j i * z i) ≠ 0
  have ha : ∃ r, A r := by
    refine ⟨n + 1, fun j i => if i = j then 1 else 0, fun z hz _ => ?_⟩
    by_contra! h'
    exact hz (funext fun j => by simpa using h' j)
  let r := Nat.find ha
  obtain ⟨L, hL⟩ := show A r from Nat.find_spec ha
  by_cases hr : r ≤ k + 1
  · refine ⟨fun j => if hj : j.val < r then L ⟨j.val, hj⟩ else 0, fun z hz hy => ?_⟩
    obtain ⟨j, hj⟩ := hL z hz hy
    exact ⟨j.castLE hr, by simpa [j.isLt] using hj⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have low : ∀ t, t < r → ¬ A t := fun _ ht => Nat.find_min ha ht
  clear_value r
  subst r
  let ι := Fin.castLE (show k + 2 ≤ s + 1 by omega)
  obtain ⟨p, hp, hn, hz⟩ := h (L ∘ ι)
  have hi : Function.Injective ι := Fin.castLE_injective _
  have hn' : rename ι p ≠ 0 := by
    rw [← map_zero (rename ι : MvPolynomial (Fin (k + 2)) ℂ →ₐ[ℂ] _)]
    exact (rename_injective ι hi).ne hn
  obtain ⟨M, hM⟩ := one_less L (rename ι p) hp.rename_isHomogeneous hn' hm
  exfalso
  apply low s (Nat.lt_succ_self s)
  refine ⟨M, fun z hne hy => ?_⟩
  obtain ⟨j,hj⟩ := hL z hne hy
  by_contra! hb
  exact hj (hM z (by rw [eval_rename]; exact hz z hne hy) hb j)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.lean#L64-L113 (via LTS Wiki)
-- The next two lemmas are from @AnilAlapati.
lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]


open Module

lemma linear_hom {n : ℕ} (L : Fin (n+1) → ℂ) :
    (∑ j, C (L j) * MvPolynomial.X j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma mul_component {n a : ℕ} (p q : MvPolynomial (Fin n) ℂ) (hq : q.IsHomogeneous 1) :
    homogeneousComponent (a+1) (p*q) = homogeneousComponent a p * q := by
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := homogeneousComponent_isHomogeneous j p
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule _ _ |>.mpr (hj.mul hq)),
    homogeneousComponent_of_mem (mem_homogeneousSubmodule _ _ |>.mpr hj)]
  simp [ite_mul]

/-- On the affine cone, every sufficiently high homogeneous piece is generated
by the previous piece times the avoiding linear forms. -/
lemma degree_step {n k : ℕ} (E : Set (MvPolynomial (Fin (n+1)) ℂ))
    (he : ∀ p ∈ E, ∃ d, p.IsHomogeneous d)
    (g : Fin (k+1) → MvPolynomial (Fin (n+1)) ℂ) (hg : ∀ i, (g i).IsHomogeneous 1)
    (avoid : ∀ z, (∀ p ∈ E, eval z p = 0) → (∀ i, eval z (g i) = 0) → z = 0) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous (d+1) →
      ∃ q : Fin (k+1) → MvPolynomial (Fin (n+1)) ℂ, (∀ i, (q i).IsHomogeneous d) ∧
      ∀ z, (∀ r ∈ E, eval z r = 0) → eval z p = ∑ i, eval z (q i) * eval z (g i) := by
  let Z := Ideal.span (range (MvPolynomial.X : Fin (n+1) → MvPolynomial (Fin (n+1)) ℂ))
  let J := Ideal.span E ⊔ Ideal.span (range g)
  have hr : Z ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
    rw [mem_zeroLocus_iff] at hz
    have hz0 : z = 0 := by
      apply avoid
      · exact fun p hp => by simpa only [aeval_eq_eval] using hz p ((show Ideal.span E ≤ J from le_sup_left) (Ideal.subset_span hp))
      · exact fun j => by simpa only [aeval_eq_eval] using hz (g j) ((show Ideal.span (range g) ≤ J from le_sup_right)
            (Ideal.subset_span (mem_range_self j)))
    simp [hz0]
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨N, fun d hd p hp => ?_⟩
  have hm : p ∈ Z ^ (d+1) := by
    apply (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).mpr
    refine ⟨map C p, hp.map C, ?_⟩
    rw [eval_map]
    simp
  have hj : p ∈ J := hN (Ideal.pow_le_pow_right (by omega : N ≤ d+1) hm)
  obtain ⟨u,hu,v,hv,heq⟩ := Submodule.mem_sup.mp hj
  obtain ⟨t, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
  let : GradedAlgebra (homogeneousSubmodule (Fin (n+1)) ℂ) := MvPolynomial.gradedAlgebra
  have hu' := homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span (homogeneousSubmodule _ ℂ) E he) hu (d+1)
  refine ⟨fun i => homogeneousComponent d (t i), fun i => homogeneousComponent_isHomogeneous _ _,
    fun z hz => ?_⟩
  have hvz : eval z (homogeneousComponent (d+1) u) = 0 := by
    have ha : z ∈ zeroLocus ℂ (Ideal.span E) := by
      rw [zeroLocus_span]
      simpa only [mem_ofPred_eq, aeval_eq_eval] using hz
    simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp ha _ hu')
  have h := congrArg (homogeneousComponent (d+1)) heq
  rw [map_add, map_sum, homogeneousComponent_eq_self hp] at h
  rw [← h, map_add, hvz, zero_add, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_component _ _ (hg i), map_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-178682.lean#L854-L868 (via LTS Wiki)
lemma finrank_homogeneous (k : Type*) [Field k] (n m : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin n) k m) = n.multichoose m := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let A := ↥({d : Fin n →₀ ℕ | d.degree = m} : Set (Fin n →₀ ℕ))
  let e : Sym (Fin n) m ≃ A := (Sym.equivNatSum (Fin n) m).trans
    ((Equiv.refl _).subtypeEquiv (by
      intro p
      simp only [Equiv.refl_apply, Set.mem_ofPred_eq, Finsupp.degree_apply, Finsupp.sum, id_eq]))
  let ft : Fintype A := Fintype.ofEquiv _ e
  have he : _ ≃ₗ[k] (A →₀ k) := AddMonoidAlgebra.supportedEquivFinsupp
    (R := k) (S := k) {d : Fin n →₀ ℕ | d.degree = m}
  rw [he.finrank_eq, @Module.finrank_finsupp_self k _ _ A ft]
  exact (@Fintype.card_congr A _ ft _ e.symm).trans
    (by simpa using Sym.card_sym_eq_multichoose (Fin n) m)

lemma degree_large (k N C : ℕ) :
    ∃ d : ℕ, 0 < N+d ∧ C * (k+1).multichoose d < (k+2).multichoose (N+d) := by
  let d := (k+1)*C+1
  refine ⟨d, by unfold d; omega, ?_⟩
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show k+1+d-1 = d+k by omega,
    show k+2+(N+d)-1 = (N+d)+(k+1) by omega, Nat.choose_symm_add, Nat.choose_symm_add]
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose (k+1) (show d+k+1 ≤ N+d+(k+1) by omega))
  apply lt_of_mul_lt_mul_right (a := k+1)
  rw [← Nat.add_one_mul_choose_eq]
  calc
    _ = (k+1)*C * (d+k).choose k := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold d; omega) (Nat.choose_pos (by omega))
  exact Nat.zero_le _

/-- A fixed basis in degree N and degree d polynomials in the avoiding forms
span the restrictions in degree N+d. -/
lemma graded_expansion {n k N t : ℕ} (Z : Set (Fin n → ℂ))
    (g : Fin (k+1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ d ≥ N, ∀ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous (d+1) →
      ∃ q : Fin (k+1) → MvPolynomial (Fin n) ℂ, (∀ i, (q i).IsHomogeneous d) ∧
        ∀ z ∈ Z, eval z p = ∑ i, eval z (q i) * eval z (g i))
    (e : Module.Basis (Fin t) ℂ (homogeneousSubmodule (Fin n) ℂ N))
    (d : ℕ) (p : MvPolynomial (Fin n) ℂ) (hp : p.IsHomogeneous (N+d)) :
    ∃ q : Fin t → homogeneousSubmodule (Fin (k+1)) ℂ d,
      ∀ z ∈ Z, eval z p = ∑ j, eval (fun i => eval z (g i)) (q j).val * eval z (e j).val := by
  induction d generalizing p with
  | zero =>
    let x : homogeneousSubmodule (Fin n) ℂ N := ⟨p,hp⟩
    refine ⟨fun i => ⟨C (e.repr x i), isHomogeneous_C _ _⟩, fun z _ => ?_⟩
    have h := congrArg (fun y : homogeneousSubmodule (Fin n) ℂ N => eval z y.val)
      (e.sum_repr x)
    simpa only [Submodule.coe_sum, SetLike.val_smul, map_sum, smul_eval, eval_C] using h.symm
  | succ d ih =>
    obtain ⟨a, ha, hf⟩ := hg (N+d) (by omega) p hp
    choose b hb using fun i => ih (a i) (ha i)
    refine ⟨fun j => ⟨∑ i, (b i j).val * MvPolynomial.X i,
      IsHomogeneous.sum _ _ _ (fun i _ =>
        IsHomogeneous.mul (show (b i j).val.IsHomogeneous d from (b i j).property)
          (isHomogeneous_X _ _))⟩, fun z hz => ?_⟩
    rw [hf z hz]
    simp only [fun i => hb i z hz, map_sum, map_mul, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-- With t basis elements in degree N, there are at most t times
multichoose (k+1) d independent restrictions. For large d the degree N+d
polynomials on k+2 variables outnumber them, independently of the projection. -/
lemma uniform_relations {n k : ℕ} (Y : Set (HSpace n)) (hY : SmallSupport n k Y) :
    ∃ m : ℕ, 0 < m ∧ ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
      ∃ p : MvPolynomial (Fin (k+2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
        ∀ z, z ≠ 0 → projPt z ∈ Y → eval (fun j => ∑ i, L j i * z i) p = 0 := by
  classical
  obtain ⟨⟨E, he, hy⟩, M, hM⟩ := hY
  let g := fun i => ∑ j, C (M i j) * MvPolynomial.X j
  let Z := {z | ∀ p ∈ E, eval z p = 0}
  have avoid : ∀ z, (∀ p ∈ E, eval z p = 0) → (∀ i, eval z (g i) = 0) → z = 0 := by
    intro z hz h
    by_contra hn
    obtain ⟨i, hi⟩ := hM z hn ((hy _).mpr ⟨z, hn, rfl, hz⟩)
    exact hi (by simpa [g] using h i)
  obtain ⟨N, hN⟩ := degree_step E he g (fun i => linear_hom (M i)) avoid
  let V := homogeneousSubmodule (Fin (n+1)) ℂ N
  have : Module.Finite ℂ ↥V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let t := finrank ℂ ↥V
  let e := Module.finBasis ℂ ↥V
  obtain ⟨d, hd, hdt⟩ := degree_large k N t
  let W := homogeneousSubmodule (Fin (k+1)) ℂ d
  let P := homogeneousSubmodule (Fin (k+2)) ℂ (N+d)
  have : Module.Finite ℂ ↥W := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let A : (Fin t → ↥W) →ₗ[ℂ] (↥Z → ℂ) :=
    { toFun := fun q z =>
        ∑ j, eval (fun i => eval z.val (g i)) (q j).val * eval z.val (e j).val
      map_add' := by
        intro u v
        funext z
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a q
        funext z
        simp [smul_eval, Finset.mul_sum, mul_assoc] }
  refine ⟨N+d, hd, fun L => ?_⟩
  let L' := fun (z : Fin (n+1) → ℂ) (j : Fin (k+2)) => ∑ i, L j i * z i
  let B : ↥P →ₗ[ℂ] (↥Z → ℂ) :=
    { toFun := fun p z => eval (L' z.val) p.val
      map_add' := by intro u v; funext z; simp
      map_smul' := by intro a p; funext z; simp [smul_eval] }
  have hB (p : ↥P) : B p ∈ LinearMap.range A := by
    obtain ⟨u, hu, hpu⟩ := eval_linear L p.val (show p.val.IsHomogeneous (N+d) from p.property)
    obtain ⟨q,hq⟩ := graded_expansion Z g hN e d u hu
    exact ⟨q, funext fun z => (hq z.val z.property).symm.trans (hpu z.val)⟩
  have hn : ¬Function.Injective B := by
    intro hin
    have hi : Function.Injective (B.codRestrict (LinearMap.range A) hB) :=
      fun _ _ h => hin (congrArg Subtype.val h)
    have hle := (LinearMap.finrank_le_finrank_of_injective hi).trans A.finrank_range_le
    have eq : finrank ℂ (Fin t → ↥W) = t * (k+1).multichoose d := by
      rw [Module.finrank_pi_fintype]
      simp [W, finrank_homogeneous]
    rw [eq, show finrank ℂ ↥P = (k+2).multichoose (N+d) from finrank_homogeneous _ _ _] at hle
    exact hdt.not_ge hle
  obtain ⟨p,hp,hBp⟩ : ∃ p : ↥P, p ≠ 0 ∧ B p = 0 := by
    by_contra! h
    apply hn
    intro p q heq
    by_contra hne
    exact h _ (sub_ne_zero.mpr hne) (by rw [map_sub, heq, sub_self])
  have hph : p.val.IsHomogeneous (N+d) := p.property
  refine ⟨p.val, hph, fun h => hp (Subtype.ext h), fun z hz hzy => ?_⟩
  obtain ⟨w, hw, hwz, hew⟩ := (hy _).mp hzy
  obtain ⟨a, _, ha⟩ := (projPt_eq_iff hz hw).mp hwz.symm
  have hL : L' z = a • L' w := by
    funext j
    simp only [L', ha, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw0 : eval (L' w) p.val = 0 := congrFun hBp ⟨w, hew⟩
  change eval (L' z) p.val = 0
  rw [hL, homogeneous_scale hph, hw0, mul_zero]

/-- Projection criterion with a single degree for all linear maps.
The forward direction follows by counting homogeneous forms on the cone. -/
lemma small_iff {n k : ℕ} {Y : Set (HSpace n)} (hy : ProjAlg n Y) :
    SmallSupport n k Y ↔ ∃ m : ℕ, 0 < m ∧ ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
      ∃ p : MvPolynomial (Fin (k+2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
        ∀ z, z ≠ 0 → projPt z ∈ Y → eval (fun j => ∑ i, L j i * z i) p = 0 :=
  ⟨uniform_relations Y, fun ⟨_,hm,h⟩ => project_away hm Y hy h⟩

lemma project_continuous {n : ℕ} {D : Type} [TopologicalSpace D]
    (z : D → Fin (n + 1) → ℂ) (hc : Continuous z) (h : ∀ x, z x ≠ 0) :
    Continuous fun x => projPt (z x) := by
  refine continuous_pi fun ij => ?_
  unfold projPt
  exact ((continuous_apply _ |>.comp hc).mul (continuous_apply _ |>.comp hc).star).div
    (continuous_finsetSum _ (fun j _ => (continuous_apply j |>.comp hc).mul
      (continuous_apply j |>.comp hc).star)) (fun x => sum_mul_star_ne_zero (h x))

lemma unit_lift {n : ℕ} (E : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hE : ∀ p ∈ E, ∃ m, p.IsHomogeneous m)
    (z : Fin (n + 1) → ℂ) (hz : z ≠ 0) (h : ∀ p ∈ E, eval z p = 0) :
    ∃ w, ‖w‖ = 1 ∧ (∀ p ∈ E, eval w p = 0) ∧ projPt w = projPt z := by
  let a : ℂ := (↑‖z‖ : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  refine ⟨a • z, ?_, ?_, (projPt_eq_iff (smul_ne_zero ha hz) hz).mpr ⟨a, ha, fun i => rfl⟩⟩
  · rw [norm_smul, show ‖a‖ = ‖z‖⁻¹ by simp [a], inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · intro p hp
    obtain ⟨m, hm⟩ := hE p hp
    rw [homogeneous_scale hm, h p hp, mul_zero]

lemma compact_lifts {n : ℕ} (E : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    IsCompact {z : Fin (n + 1) → ℂ | ‖z‖ = 1 ∧ ∀ p ∈ E, eval z p = 0} := by
  have h : IsClosed (⋂ p ∈ E, {z | eval z p = 0}) :=
    isClosed_biInter fun p _ => isClosed_eq (continuous_eval p) continuous_const
  simpa [Metric.sphere, Set.ofPred_and, Set.iInter_ofPred] using
    (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).inter_right h

open Filter
/-- Split off the two faces adjacent to the repeated vertex. They telescope.
The remaining faces cancel by an involution on the pair of indices. -/
lemma prism_sum {r : ℕ} {A : Type} [AddCommGroup A] [Module ℚ A]
    (p : Fin (r + 1) → Fin (r + 2) → A)
    (m : ℕ → A) (q : Fin (r + 1) → Fin r → A)
    (h₀ : ∀ i, p i i.castSucc = m i.val)
    (h₁ : ∀ i, p i i.succ = m (i.val + 1))
    (hs : ∀ i j, p i (i.castSucc.succAbove (i.succAbove j)) =
      q (i.succAbove j) (j.predAbove i)) :
    (∑ i, ∑ j, ((-1 : ℚ) ^ (i.val + j.val)) • p i j) +
      (∑ i, ∑ j, ((-1 : ℚ) ^ (i.val + j.val)) • q i j) = m 0 - m (r + 1) := by
  let a := fun i : Fin (r + 1) => fun j : Fin r =>
    ((-1 : ℚ) ^ (i.val + (i.castSucc.succAbove (i.succAbove j)).val)) •
      p i (i.castSucc.succAbove (i.succAbove j))
  have row (i : Fin (r + 1)) :
      (∑ j : Fin (r + 2), ((-1 : ℚ) ^ (i.val + j.val)) • p i j) =
      m i.val - m (i.val + 1) + ∑ j, a i j := by
    rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i,
      Fin.succAbove_castSucc_self, h₀, h₁, Fin.val_castSucc, Fin.val_succ, ← add_assoc,
      ← add_assoc, ← two_mul, pow_succ, pow_mul]
    norm_num [a, sub_eq_add_neg]
  simp_rw [row]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => m i - m (i + 1)),
    Finset.sum_range_sub', add_assoc]
  let g := fun x : Fin (r + 1) × Fin r => (x.1.succAbove x.2, x.2.predAbove x.1)
  have hg : Function.Involutive g := fun x => Prod.ext
    (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
  let e : (Fin (r + 1) × Fin r) ≃ (Fin (r + 1) × Fin r) := ⟨g,g,hg,hg⟩
  have eq : (∑ i, ∑ j, a i j) =
      -(∑ i, ∑ j, ((-1 : ℚ) ^ (i.val + j.val)) • q i j) := by
    rw [← Fintype.sum_prod_type (fun x : Fin (r + 1) × Fin r => a x.1 x.2),
      ← Fintype.sum_prod_type (fun x : Fin (r + 1) × Fin r =>
        ((-1 : ℚ) ^ (x.1.val + x.2.val)) • q x.1 x.2), ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨i,j⟩
    have hij : i.val + (i.castSucc.succAbove (i.succAbove j)).val =
        (i.succAbove j).val + (j.predAbove i).val + 1 := by
      simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val, apply_dite Fin.val, Fin.val_succ, Fin.val_pred, Fin.coe_castPred]
      split_ifs <;> omega
    simp only [a, hs, hij, pow_succ, mul_neg_one, neg_smul]
    rfl
  rw [eq, neg_add_cancel, add_zero]

lemma constant_time {r : ℕ} (i : Fin 2) (t : BarySimplex r) :
    _root_.stdSimplex.map (fun _ => i) t = _root_.stdSimplex.vertex i := by
  apply Subtype.ext
  funext j
  change (_root_.stdSimplex.map (fun _ => i) t) j = (_root_.stdSimplex.vertex (S := ℝ) i) j
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases h : i = j
  · subst j
    simp [_root_.stdSimplex.sum_eq_one]
  · simp [h]

lemma collapsed_face {r : ℕ} (i : Fin (r + 2)) (j : Fin (r + 1)) :
    i.predAbove ∘ (i.castSucc.succAbove (i.succAbove j)).succAbove =
      (i.succAbove j).succAbove ∘ (j.predAbove i).predAbove ∧
    (fun x => if x.val < i.val + 1 then (0 : Fin 2) else 1) ∘
        (i.castSucc.succAbove (i.succAbove j)).succAbove =
      (fun x : Fin (r + 2) => if x.val < (j.predAbove i).val + 1 then 0 else 1) := by
  constructor
  · funext a
    ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def,
      Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred,
      dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  · funext a
    simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def,
      Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred,
      dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> first | rfl | omega

lemma special_faces {r : ℕ} (i : Fin (r + 1)) :
    i.predAbove ∘ i.castSucc.succAbove = id ∧ i.predAbove ∘ i.succ.succAbove = id ∧
    (fun x => if x.val < i.val + 1 then (0 : Fin 2) else 1) ∘ i.castSucc.succAbove =
      (fun x : Fin (r + 1) => if x.val < i.val then 0 else 1) ∧
    (fun x => if x.val < i.val + 1 then (0 : Fin 2) else 1) ∘ i.succ.succAbove =
      (fun x : Fin (r + 1) => if x.val < i.val + 1 then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def,
      Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred,
      dite_eq_ite, apply_ite Fin.val, Fin.val_succ, id_eq]
    split_ifs <;> omega

lemma supported_sum {E : Type} [TopologicalSpace E] {Y : Set E} {r : ℕ}
    {ι : Type} (s : Finset ι) (g : ι → Chain r E)
    (hg : ∀ i ∈ s, ChainIn Y (g i)) : ChainIn Y (∑ i ∈ s, g i) := by
  intro σ hσ t
  by_contra hn
  apply hσ
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by
    by_contra h
    exact hn (hg i hi σ h t)

lemma supported_single {E : Type} [TopologicalSpace E] {Y : Set E} {r : ℕ}
    {s : Simplex r E} (hs : ∀ t, s t ∈ Y) (q : ℚ) : ChainIn Y (Finsupp.single s q) := by
  classical
  intro u hu
  by_cases h : s = u
  · exact h ▸ hs
  · exact False.elim (hu (Finsupp.single_eq_of_ne (Ne.symm h)))

lemma supported_extension {E : Type} [TopologicalSpace E] {r p : ℕ}
    (c : Chain r E) (f : Simplex r E → Chain p E) {Y : Set E}
    (h : ∀ s, c s ≠ 0 → ChainIn Y (f s)) :
    ChainIn Y (Finsupp.linearCombination ℚ f c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine supported_sum _ _ fun s hs u hu => h s (Finsupp.mem_support_iff.mp hs) u ?_
  exact fun hz => hu (by rw [Finsupp.smul_apply, hz, smul_zero])

lemma boundary_single {E : Type} [TopologicalSpace E] {r : ℕ}
    (s : Simplex (r + 1) E) :
    boundary r (Finsupp.single s 1) =
      ∑ i : Fin (r + 2), ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  simp [boundary, Finsupp.linearCombination_single, Finsupp.smul_single]

lemma extend_at_basis {E V : Type} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]
    {r : ℕ} {f g : Chain r E →ₗ[ℚ] V} (c : Chain r E)
    (h : ∀ s, c s ≠ 0 → f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f c = g c := by
  have eq : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single c).symm
  conv_lhs => rw [eq, map_sum]
  conv_rhs => rw [eq, map_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [map_smul, map_smul, h s (Finsupp.mem_support_iff.mp hs)]

end HodgeSupport
namespace CoordinateCriteria
open OMA.S_wp_hodge_conjecture HodgeSupport
open MvPolynomial Set Metric TopologicalSpace
open scoped Topology

lemma dependent_from_coordinates {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hc : ∀ e : Fin r → Fin n, ∃ p : MvPolynomial (Fin r) ℂ,
      p ≠ 0 ∧ rename e p ∈ I) (f : Fin r → MvPolynomial (Fin n) ℂ) :
    ∃ p : MvPolynomial (Fin r) ℂ, p ≠ 0 ∧ aeval f p ∈ I := by
  classical
  by_contra! hn
  let S := (nonZeroDivisors (MvPolynomial (Fin r) ℂ)).map (aeval f).toMonoidHom
  have hd : Disjoint (I : Set (MvPolynomial (Fin n) ℂ)) (S : Set (MvPolynomial (Fin n) ℂ)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨p,hp,rfl⟩
    exact hn p (mem_nonZeroDivisors_iff_ne_zero.mp hp) hx
  obtain ⟨P,hP,hI,hPS⟩ := Ideal.exists_le_prime_disjoint I S hd
  let A := MvPolynomial (Fin n) ℂ ⧸ P
  let π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ P
  have hi : AlgebraicIndependent ℂ (fun i => π (f i)) := by
    unfold AlgebraicIndependent
    rw [← comp_aeval]
    intro a b h
    by_contra hne
    have hm : aeval f (a-b) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (π.comp (aeval f)) (a-b) = 0
      rw [map_sub, h, sub_self]
    exact Set.disjoint_left.mp hPS hm
      ⟨a-b, mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hne), rfl⟩
  let x : Fin n → A := fun i => π (MvPolynomial.X i)
  have ht : Algebra.adjoin ℂ (range x) = ⊤ := by
    rw [show range x = π '' range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)
        from (Set.range_comp π MvPolynomial.X), Algebra.adjoin_image, adjoin_range_X]
    apply top_unique
    intro a _
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, by trivial, rfl⟩
  have ha : Algebra.IsAlgebraic (Algebra.adjoin ℂ (range x)) A := by
    rw [ht]
    exact ⟨fun a => (isIntegral_algebraMap (A := A) (x := (⟨a, by trivial⟩ : (⊤ : Subalgebra ℂ A)))).isAlgebraic⟩
  obtain ⟨t, htx, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (range x)
  obtain ⟨v⟩ := (Cardinal.le_def (Fin r) t).mp
    (hi.cardinalMk_le_trdeg.trans_eq hb.cardinalMk_eq_trdeg.symm)
  choose e he using fun i => htx (v i).property
  obtain ⟨p,hp,hpi⟩ := hc e
  have hzero : π (rename e p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hI hpi)
  have hmap : π.comp (rename e) = aeval (fun i => (v i).val) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    exact he i
  apply hp
  apply (hb.1.comp v v.injective)
  rw [map_zero]
  change aeval (fun i => (v i).val) p = 0
  rw [← hmap]
  exact hzero

lemma graded_substitution {n r : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ)
    (hf : ∀ i, (f i).IsHomogeneous 1) (p : MvPolynomial (Fin r) ℂ) (m : ℕ) :
    homogeneousComponent m (aeval f p) = aeval f (homogeneousComponent m p) := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := homogeneousComponent_isHomogeneous j p
  have hf' := hj.aeval f hf
  rw [one_mul] at hf'
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule _ _ |>.mpr hf'),
    homogeneousComponent_of_mem (mem_homogeneousSubmodule _ _ |>.mpr hj)]
  split <;> simp

lemma graded_dependence {n r : ℕ} (E : Set (MvPolynomial (Fin n) ℂ))
    (he : ∀ p ∈ E, ∃ d, p.IsHomogeneous d)
    (hc : ∀ e : Fin (r+1) → Fin n, ∃ p : MvPolynomial (Fin (r+1)) ℂ,
      p ≠ 0 ∧ rename e p ∈ (Ideal.span E).radical)
    (f : Fin (r+1) → MvPolynomial (Fin n) ℂ) (hf : ∀ i, (f i).IsHomogeneous 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : MvPolynomial (Fin (r+1)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      aeval f p ∈ (Ideal.span E).radical := by
  obtain ⟨p,hp,hi⟩ := dependent_from_coordinates _ hc f
  let q := MvPolynomial.X (0 : Fin (r+1)) * p
  have hn : q ≠ 0 := mul_ne_zero (X_ne_zero _) hp
  have hq : aeval f q ∈ (Ideal.span E).radical := by
    unfold q
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hi
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m q ≠ 0 := by
    by_contra! hall
    apply hn
    rw [← sum_homogeneousComponent q]
    exact Finset.sum_eq_zero fun i _ => hall i
  have hm' : 0 < m := by
    by_contra! h
    apply hm
    rw [Nat.eq_zero_of_le_zero h, homogeneousComponent_zero]
    simp [q, ← MvPolynomial.constantCoeff_eq]
  let : GradedAlgebra (homogeneousSubmodule (Fin n) ℂ) := MvPolynomial.gradedAlgebra
  refine ⟨m,hm',_,homogeneousComponent_isHomogeneous _ _,hm,?_⟩
  rw [← graded_substitution f hf]
  exact homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span (homogeneousSubmodule _ ℂ) E he).radical hq m

lemma extend_relations {n k : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (h : ∀ e : Fin (k+2) → Fin (n+1), ∃ m : ℕ, 0 < m ∧
      ∃ p : MvPolynomial (Fin (k+2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y → eval (z ∘ e) p = 0)
    (L : Fin (k+2) → Fin (n+1) → ℂ) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : MvPolynomial (Fin (k+2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y → eval (fun j => ∑ i, L j i * z i) p = 0 := by
  obtain ⟨E,he,hE⟩ := hY
  have hc : ∀ e : Fin (k+2) → Fin (n+1), ∃ p : MvPolynomial (Fin (k+2)) ℂ,
      p ≠ 0 ∧ rename e p ∈ (Ideal.span E).radical := by
    intro e
    obtain ⟨m,hm,p,hp,hn,hv⟩ := h e
    refine ⟨p,hn,?_⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
    rw [aeval_eq_eval, eval_rename]
    by_cases h0 : z = 0
    · subst z
      simpa [Function.comp_def, zero_pow hm.ne'] using
        homogeneous_scale hp (0 : Fin (k+2) → ℂ) 0
    apply hv z h0
    refine (hE _).mpr ⟨z,h0,rfl,?_⟩
    rw [zeroLocus_span] at hz
    simpa only [mem_ofPred_eq, aeval_eq_eval] using hz
  let g := fun j => ∑ i, C (L j i) * MvPolynomial.X i
  obtain ⟨m,hm,p,hp,hn,hi⟩ := graded_dependence E he hc g (fun i => linear_hom _)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)] at hi
  refine ⟨m,hm,p,hp,hn,fun z hz hy => ?_⟩
  obtain ⟨w,hw,heq,hvan⟩ := (hE _).mp hy
  obtain ⟨α,_,hα⟩ := (projPt_eq_iff hz hw).mp heq.symm
  have h0 : z ∈ zeroLocus ℂ (Ideal.span E) := by
    rw [zeroLocus_span]
    intro q hq
    rw [aeval_eq_eval, show z = α • w from funext hα, homogeneous_scale (he q hq).choose_spec,
      hvan q hq, mul_zero]
  have ha := mem_vanishingIdeal_iff.mp hi z h0
  rw [aeval_eq_bind₁ g, aeval_bind₁] at ha
  simpa only [aeval_eq_eval, g, map_sum, map_mul, eval_C, eval_X] using ha

lemma project_away_each {n k : ℕ} (Y : Set (HSpace n))
    (hY : ProjAlg n Y)
    (h : ∀ L : Fin (k + 2) → Fin (n + 1) → ℂ,
      ∃ m : ℕ, 0 < m ∧ ∃ p : MvPolynomial (Fin (k + 2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
        ∀ z, z ≠ 0 → projPt z ∈ Y → eval (fun j => ∑ i, L j i * z i) p = 0) :
    SmallSupport n k Y := by
  classical
  refine ⟨hY, ?_⟩
  let A := fun r : ℕ => ∃ L : Fin r → Fin (n + 1) → ℂ,
    ∀ z, z ≠ 0 → projPt z ∈ Y → ∃ j, (∑ i, L j i * z i) ≠ 0
  have ha : ∃ r, A r := by
    refine ⟨n + 1, fun j i => if i = j then 1 else 0, fun z hz _ => ?_⟩
    by_contra! h'
    exact hz (funext fun j => by simpa using h' j)
  let r := Nat.find ha
  obtain ⟨L, hL⟩ := show A r from Nat.find_spec ha
  by_cases hr : r ≤ k + 1
  · refine ⟨fun j => if hj : j.val < r then L ⟨j.val, hj⟩ else 0, fun z hz hy => ?_⟩
    obtain ⟨j, hj⟩ := hL z hz hy
    exact ⟨j.castLE hr, by simpa [j.isLt] using hj⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have low : ∀ t, t < r → ¬ A t := fun _ ht => Nat.find_min ha ht
  clear_value r
  subst r
  let ι := Fin.castLE (show k + 2 ≤ s + 1 by omega)
  obtain ⟨m,hm,p, hp, hn, hz⟩ := h (L ∘ ι)
  have hi : Function.Injective ι := Fin.castLE_injective _
  have hn' : rename ι p ≠ 0 := by
    rw [← map_zero (rename ι : MvPolynomial (Fin (k + 2)) ℂ →ₐ[ℂ] _)]
    exact (rename_injective ι hi).ne hn
  obtain ⟨M, hM⟩ := one_less L (rename ι p) hp.rename_isHomogeneous hn' hm
  exfalso
  apply low s (Nat.lt_succ_self s)
  refine ⟨M, fun z hne hy => ?_⟩
  obtain ⟨j,hj⟩ := hL z hne hy
  by_contra! hb
  exact hj (hM z (by rw [eval_rename]; exact hz z hne hy) hb j)

lemma coordinate_iff {n k : ℕ} {Y : Set (HSpace n)} (hy : ProjAlg n Y) :
    SmallSupport n k Y ↔
    ∀ e : Fin (k+2) → Fin (n+1), ∃ m : ℕ, 0 < m ∧
      ∃ p : MvPolynomial (Fin (k+2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y → eval (z ∘ e) p = 0 := by
  constructor
  · intro h e
    obtain ⟨m,hm,ha⟩ := uniform_relations _ h
    obtain ⟨p,hp,hn,hv⟩ := ha (fun j i => if i = e j then 1 else 0)
    exact ⟨m,hm,p,hp,hn,fun z hz hY => by simpa [Function.comp_def] using hv z hz hY⟩
  · intro h
    exact project_away_each _ hy (extend_relations hy h)

end CoordinateCriteria
namespace Incidence
open OMA.S_wp_hodge_conjecture
def chainsIn {E : Type} [TopologicalSpace E] (X : Set E) (r : ℕ) :
    Submodule ℚ (Chain r E) where
  carrier := {a | ChainIn X a}
  zero_mem' := fun _ hs => (hs rfl).elim
  add_mem' := by
    intro a b ha hb s hs u
    by_cases h : a s = 0
    · exact hb s (by simpa [Finsupp.add_apply,h] using hs) u
    · exact ha s h u
  smul_mem' := by
    intro q a ha s hs u
    apply ha s _ u
    intro h
    exact hs (by simp [Finsupp.smul_apply,h])

end Incidence
namespace SingleCocycle
open OMA.S_wp_hodge_conjecture HodgeSupport CoordinateCriteria Incidence
open MvPolynomial Set Metric TopologicalSpace

variable {n d k : ℕ} {X Y Z : Set (HSpace n)}

lemma point_equations {E : Set (MvPolynomial (Fin (n+1)) ℂ)}
    (he : ∀ p ∈ E, ∃ m, p.IsHomogeneous m)
    (hx : ∀ x, x ∈ X ↔ ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ p ∈ E, eval z p = 0)
    {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (h : projPt z ∈ X) :
    ∀ p ∈ E, eval z p = 0 := by
  obtain ⟨w,hw,hwz,hv⟩ := (hx _).mp h
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff hz hw).mp hwz.symm
  intro p hp
  rw [show z = a • w from funext ha,homogeneous_scale (he p hp).choose_spec,hv p hp,mul_zero]

lemma union_alg (hy : ProjAlg n Y) (hz : ProjAlg n Z) : ProjAlg n (Y ∪ Z) := by
  obtain ⟨E,he,hE⟩ := hy
  obtain ⟨F,hf,hF⟩ := hz
  refine ⟨image2 (· * ·) E F,?_,fun x => ?_⟩
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    exact ⟨_,(he p hp).choose_spec.mul (hf q hq).choose_spec⟩
  constructor
  · rintro (h|h)
    · obtain ⟨z,hn,hx,hv⟩ := (hE _).mp h
      refine ⟨z,hn,hx,?_⟩
      rintro _ ⟨p,hp,q,_,rfl⟩
      rw [map_mul,hv p hp,zero_mul]
    · obtain ⟨z,hn,hx,hv⟩ := (hF _).mp h
      refine ⟨z,hn,hx,?_⟩
      rintro _ ⟨p,_,q,hq,rfl⟩
      rw [map_mul,hv q hq,mul_zero]
  · rintro ⟨z,hn,hx,hv⟩
    by_cases hh : ∀ p ∈ E, eval z p = 0
    · exact .inl ((hE _).mpr ⟨z,hn,hx,hh⟩)
    push Not at hh
    obtain ⟨p,hp,hp'⟩ := hh
    refine .inr ((hF _).mpr ⟨z,hn,hx,fun q hq => ?_⟩)
    have := hv (p*q) ⟨p,hp,q,hq,rfl⟩
    rw [map_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hp'

lemma small_union (hy : SmallSupport n k Y) (hz : SmallSupport n k Z) :
    SmallSupport n k (Y ∪ Z) := by
  apply (coordinate_iff (union_alg hy.1 hz.1)).mpr
  intro L
  obtain ⟨m,hm,p,hp,hn,hv⟩ := (coordinate_iff hy.1).mp hy L
  obtain ⟨r,hr,q,hq,hn',hw⟩ := (coordinate_iff hz.1).mp hz L
  refine ⟨m+r, by omega, p*q, hp.mul hq, mul_ne_zero hn hn',?_⟩
  rintro z h (h'|h')
  · rw [map_mul,hv z h h',zero_mul]
  · rw [map_mul,hw z h h',mul_zero]

lemma small_empty (n k : ℕ) : SmallSupport n k ∅ := by
  refine ⟨⟨{1},?_,fun x => ?_⟩,0,fun _ _ h => h.elim⟩
  · intro p hp
    rw [mem_singleton_iff] at hp
    subst p
    exact ⟨0,by simpa using isHomogeneous_C (Fin (n+1)) (1 : ℂ)⟩
  constructor
  · exact fun h => h.elim
  · rintro ⟨z,_,_,h⟩
    simpa using h 1 (mem_singleton _)

end SingleCocycle
namespace PolynomialDescent
open OMA.S_wp_hodge_conjecture HodgeSupport
open MvPolynomial Set Metric TopologicalSpace Filter
open scoped Topology

abbrev Pair (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Poly (n : ℕ) := MvPolynomial (Bool × Pair n) ℂ

noncomputable def inputs {n : ℕ} (x : HSpace n) (p : Bool × Pair n) : ℂ :=
  if p.1 then star (x p.2) else x p.2

noncomputable def energy {n : ℕ} (S : Finset (Poly n)) (x : HSpace n) : ℝ :=
  ∑ p ∈ S, ‖eval (inputs x) p‖ ^ 2

lemma energy_nonneg {n : ℕ} (S : Finset (Poly n)) (x : HSpace n) : 0 ≤ energy S x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_cont {n : ℕ} (S : Finset (Poly n)) : Continuous (energy S) := by
  have hi : Continuous (inputs (n := n)) := by
    apply continuous_pi
    rintro ⟨b,i⟩
    cases b
    · exact continuous_apply i
    · exact (continuous_apply i).star
  exact continuous_finsetSum _ fun p _ => (((continuous_eval p).comp hi).norm).pow 2

lemma finite_energy {n : ℕ} (E : Set (Poly n)) :
    ∃ S : Finset (Poly n), ∀ x, energy S x = 0 ↔ ∀ p ∈ E, eval (inputs x) p = 0 := by
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (Ideal.span E)
  refine ⟨S,fun x => ?_⟩
  have hk (A : Set (Poly n)) :
      (∀ p ∈ A, eval (inputs x) p = 0) ↔
        Ideal.span A ≤ RingHom.ker (eval (inputs x)) := by
    rw [Ideal.span_le]
    rfl
  have he : Ideal.span (↑S : Set (Poly n)) = Ideal.span E := hS
  rw [hk E, ← he, ← hk]
  simp only [energy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff, norm_eq_zero, Finset.mem_coe]

noncomputable def col {n : ℕ} (x : HSpace n) (j i : Fin (n+1)) := x (i,j)

lemma col_of_point {n : ℕ} {z : Fin (n+1) → ℂ} (j : Fin (n+1)) :
    ∃ a : ℂ, col (projPt z) j = a • z := by
  refine ⟨star (z j) / (∑ i, z i * star (z i)),?_⟩
  funext i
  simp only [col, projPt, Pi.smul_apply, smul_eq_mul]
  ring

/-- Matrix equations for projective algebraic sets in the prescribed
embedding. The trace condition guarantees at least one nonzero column. -/
lemma matrix_equations {n : ℕ} {Y : Set (HSpace n)} (hy : ProjAlg n Y) :
    ∃ S : Finset (Poly n), ∀ x, energy S x = 0 ↔ x ∈ Y := by
  classical
  obtain ⟨E,he,hx⟩ := hy
  let u := fun ij : Pair n => (MvPolynomial.X (false,ij) : Poly n)
  let v := fun ij : Pair n => (MvPolynomial.X (true,ij) : Poly n)
  let tr := (∑ i, u (i,i)) - 1
  let rel := fun q : Fin (n+1) × Pair n =>
    u q.2 * (∑ i, u (i,q.1)*v (i,q.1)) - u (q.2.1,q.1) * v (q.2.2,q.1)
  let r := fun q : Fin (n+1) × ↥E => rename (fun i => (false, (i,q.1))) q.2.val
  obtain ⟨S,hS⟩ := finite_energy (insert tr (range rel ∪ range r))
  refine ⟨S,fun x => ?_⟩
  rw [hS,hx]
  have ht : eval (inputs x) tr = 0 ↔ (∑ i, x (i,i)) = 1 := by
    simp [tr,u,inputs,sub_eq_zero]
  have hr (j) (ij : Pair n) :
      eval (inputs x) (rel (j,ij)) = 0 ↔
        x ij * (∑ i, col x j i * star (col x j i)) =
          col x j ij.1 * star (col x j ij.2) := by
    simp [rel,u,v,inputs,col,sub_eq_zero]
  have hs (j) (p : ↥E) : eval (inputs x) (r (j,p)) = eval (col x j) p.val := by
    unfold r
    rw [eval_rename]
    rfl
  constructor
  · intro h
    have h1 := ht.mp (h _ (mem_insert _ _))
    obtain ⟨j,hj⟩ : ∃ j, col x j ≠ 0 := by
      by_contra! hn
      have hz : (∑ i, x (i,i)) = 0 := Finset.sum_eq_zero fun i _ => congrFun (hn i) i
      exact zero_ne_one (hz.symm.trans h1)
    refine ⟨col x j,hj,?_,fun p hp => ?_⟩
    · funext ij
      apply (div_eq_iff (sum_mul_star_ne_zero hj)).mpr
      exact ((hr j ij).mp (h _ (.inr (.inl (mem_range_self _))))).symm
    · rw [← show eval (inputs x) (r (j,⟨p,hp⟩)) = eval (col x j) p from hs _ _]
      exact h _ (.inr (.inr (mem_range_self _)))
  · rintro ⟨z,hz,rfl,hv⟩ p (hp|⟨⟨j,ij⟩,rfl⟩|⟨⟨j,p⟩,rfl⟩)
    · subst p
      apply ht.mpr
      simp only [projPt,← Finset.sum_div]
      exact div_self (sum_mul_star_ne_zero hz)
    · apply (hr j ij).mpr
      by_cases h0 : col (projPt z) j = 0
      · simp [h0]
      obtain ⟨a,ha⟩ := col_of_point (z := z) j
      have hne : a ≠ 0 := by
        intro h
        exact h0 (by rw [ha,h,zero_smul])
      have heq := (projPt_eq_iff h0 hz).mpr
        ⟨a,hne,fun i => congrFun ha i⟩
      exact ((div_eq_iff (sum_mul_star_ne_zero h0)).mp (congrFun heq ij)).symm
    · obtain ⟨a,ha⟩ := col_of_point (z := z) j
      rw [hs,ha,homogeneous_scale (he p.val p.property).choose_spec,hv p.val p.property,mul_zero]

lemma compact_projective {n : ℕ} {Y : Set (HSpace n)} (hy : ProjAlg n Y) : IsCompact Y := by
  obtain ⟨E,he,hx⟩ := hy
  let D := {z : Fin (n + 1) → ℂ | ‖z‖ = 1 ∧ ∀ p ∈ E, eval z p = 0}
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp (compact_lifts E)
  have hnz (z : ↥D) : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property.1]; norm_num)
  have hx' : Y = range (fun z : ↥D => projPt z.val) := by
    ext x
    constructor
    · intro hx''
      obtain ⟨z,hz,hez,hEz⟩ := (hx x).mp hx''
      obtain ⟨w,hw,hEw,hwz⟩ := unit_lift E he z hz hEz
      exact ⟨⟨w,hw,hEw⟩,hwz.trans hez⟩
    · rintro ⟨z,rfl⟩
      exact (hx _).mpr ⟨z.val,hnz z,rfl,z.property.2⟩
  rw [hx']
  exact isCompact_range (project_continuous _ continuous_subtype_val hnz)

end PolynomialDescent
namespace PolynomialSelection
open Set MvPolynomial
open scoped Polynomial

/-- Pigeonhole bound on a monomial above the degree of the largest
monomial whose exponents are all below d+1. -/
lemma high_power {σ : Type} [Fintype σ] {d : ℕ} (a : σ →₀ ℕ)
    (ha : Fintype.card σ * d < Finsupp.degree a) :
    ∃ i : σ, ∃ b : σ →₀ ℕ, a = b + Finsupp.single i (d+1) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, d+1 ≤ a i := by
    by_contra! h
    have h' : (∑ i, a i) ≤ ∑ _i : σ, d :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
    apply ha.not_ge
    change (a.sum fun _ e => e) ≤ _
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using h'
  exact ⟨i,_,(tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm⟩

section
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]

lemma compress_one {d : ℕ} (c : R) (p : σ → MvPolynomial σ R)
    (hp : ∀ i, (p i).totalDegree ≤ d)
    (x : σ → A) (hx : ∀ i, algebraMap R A c * x i ^ (d+1) = aeval x (p i))
    (q : MvPolynomial σ R) (hq : q.totalDegree ≤ Fintype.card σ * d + 1) :
    algebraMap R A c * aeval x q ∈
      (restrictTotalDegree σ R (Fintype.card σ * d)).map (aeval x).toLinearMap := by
  classical
  let M := (restrictTotalDegree σ R (Fintype.card σ * d)).map (aeval x).toLinearMap
  rw [q.as_sum, map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro a ha
  have hd : Finsupp.degree a ≤ Fintype.card σ * d + 1 := (le_totalDegree ha).trans hq
  let r := coeff a q
  change algebraMap R A c * aeval x (monomial a r) ∈ M
  by_cases h : Finsupp.degree a ≤ Fintype.card σ * d
  · rw [← Algebra.smul_def]
    apply M.smul_mem
    exact ⟨_,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_monomial_le a r).trans h),rfl⟩
  obtain ⟨i,b,he⟩ := high_power a (lt_of_not_ge h)
  rw [he, map_add, Finsupp.degree_single] at hd
  rw [he, monomial_add_single, map_mul, map_pow, aeval_X, mul_left_comm, hx, ← map_mul]
  refine ⟨_,(mem_restrictTotalDegree _ _ _).mpr ?_,rfl⟩
  exact (totalDegree_mul _ _).trans ((add_le_add
    (show (monomial b r).totalDegree ≤ Finsupp.degree b from totalDegree_monomial_le _ _)
    (hp i)).trans (by omega))

/-- Scaling by the leading coefficient makes a coordinate integral. The
coefficient need not be invertible, so a degenerating parameter is allowed. -/
lemma scaled_integral [Nontrivial R] [IsNoetherianRing R] {d : ℕ} (c : R) (p : σ → MvPolynomial σ R)
    (hp : ∀ i, (p i).totalDegree ≤ d)
    (x : σ → A) (hx : ∀ i, algebraMap R A c * x i ^ (d+1) = aeval x (p i))
    (j : σ) : IsIntegral R (algebraMap R A c * x j) := by
  let y := algebraMap R A c * x j
  let U := restrictTotalDegree σ R (Fintype.card σ * d)
  let M := U.map (aeval x).toLinearMap
  have hone : (1 : A) ∈ M :=
    ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one (aeval x)⟩
  have hstep (z : A) (hz : z ∈ M) : y*z ∈ M := by
    obtain ⟨q,hq,rfl⟩ := hz
    have hd := (mem_restrictTotalDegree _ _ _).mp hq
    have hq' : (q * MvPolynomial.X j).totalDegree ≤ Fintype.card σ * d + 1 := by
      exact (totalDegree_mul _ _).trans (add_le_add hd (le_of_eq (totalDegree_X _)))
    have ht := compress_one c p hp x hx _ hq'
    rw [map_mul, aeval_X, mul_comm (aeval x q), ← mul_assoc] at ht
    exact ht
  have hsub : (Algebra.adjoin R {y}).toSubmodule ≤ M := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rintro _ ⟨f,rfl⟩
    change Polynomial.aeval y f ∈ M
    induction f using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add]; exact M.add_mem hg hh
    | monomial n a =>
      have hpow (n : ℕ) : y^n ∈ M := by
        induction n with
        | zero => simpa using hone
        | succ n ih => rw [pow_succ']; exact hstep _ ih
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, ← Algebra.smul_def]
      exact M.smul_mem _ (hpow n)
  have : Module.Finite R ↥M := Module.Finite.map _ _
  exact isIntegral_of_submodule_noetherian _ (isNoetherian_of_le hsub) y
    (Algebra.subset_adjoin (mem_singleton _))
end
open Filter Topology
noncomputable section
variable {E : Type} [TopologicalSpace E]

def cost (a q r : E → ℝ) (t : ℝ) (x : E) := a x + t * q x + t^2 * r x

lemma compact_limit {K : Set E} (hK : IsCompact K) (g : ℝ → E)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ K) :
    ∃ z ∈ K, ∃ L : Filter ℝ, L.NeBot ∧ L ≤ 𝓝[>] 0 ∧ Tendsto g L (𝓝 z) := by
  obtain ⟨z,hz,hc⟩ := hK.exists_clusterPt (f := Filter.map g (𝓝[>] 0))
    (le_principal_iff.mpr h)
  exact ⟨z,hz,comap g (𝓝 z) ⊓ 𝓝[>] 0,(map_neBot_iff g).mp (by rw [Filter.push_pull']; exact hc),
    inf_le_right,tendsto_comap.mono_left inf_le_left⟩

/-- A compact sublevel of the penalty suffices. The approximants are
global minima, so there are no boundary terms in their first variations. -/
lemma constrained_limit (a q r : E → ℝ)
    (ha : Continuous a) (hq : Continuous q) (hr : Continuous r)
    (han : ∀ x, 0 ≤ a x) (hqn : ∀ x, 0 ≤ q x) (hrn : ∀ x, 0 ≤ r x)
    (hk : IsCompact {x | a x ≤ 1}) (x : E) (hx : a x = 0) :
    ∃ z, a z = 0 ∧ (∀ y, a y = 0 → q z ≤ q y) ∧
      (0,z) ∈ closure {w : ℝ × E | 0 < w.1 ∧ ∀ u, cost a q r w.1 w.2 ≤ cost a q r w.1 u} := by
  let K := {x | a x ≤ 1}
  have sub (t : ℝ) (ht : 0 < t) (u : E) : a u ≤ cost a q r t u :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ht.le (hqn u)))
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (hrn u)))
  have hxK : x ∈ K := show a x ≤ 1 by simp [hx]
  have ex (t : ℝ) : ∃ y ∈ K, IsMinOn (cost a q r t) K y := by
    apply hk.exists_isMinOn ⟨_,hxK⟩
    unfold cost
    fun_prop
  choose g hg hm using ex
  obtain ⟨z,_,L,hL,hL',hz⟩ := compact_limit hk g (Eventually.of_forall hg)
  have ht : Tendsto (fun t => t) L (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left (hL'.trans nhdsWithin_le_nhds)
  have pos : ∀ᶠ t in L, 0 < t := hL' self_mem_nhdsWithin
  have small : Tendsto (fun t => cost a q r t x) L (𝓝 0) := by
    simpa [cost,hx] using (tendsto_const_nhds (x := a x) |>.add (ht.mul
      (tendsto_const_nhds (x := q x)))).add ((ht.pow 2).mul (tendsto_const_nhds (x := r x)))
  have hmin : ∀ᶠ t in L, ∀ u, cost a q r t (g t) ≤ cost a q r t u := by
    filter_upwards [pos,small.eventually (gt_mem_nhds zero_lt_one)] with t hp htx
    intro u
    by_cases hu : a u ≤ 1
    · exact hm t hu
    exact (hm t hxK).trans (le_trans (le_of_lt htx) ((le_of_not_ge hu).trans (sub t hp u)))
  refine ⟨z, le_antisymm ?_ (han z), ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto (ha.continuousAt.tendsto.comp hz) small ?_
    filter_upwards [pos,hmin] with t hp h
    exact (sub t hp (g t)).trans (h x)
  · intro y hy
    have hlim : Tendsto (fun t => q y + t * r y) L (𝓝 (q y)) := by
      simpa using (tendsto_const_nhds (x := q y)).add (ht.mul (tendsto_const_nhds (x := r y)))
    refine le_of_tendsto_of_tendsto (hq.continuousAt.tendsto.comp hz) hlim ?_
    filter_upwards [pos,hmin] with t hp h
    change q (g t) ≤ q y + t * r y
    apply le_of_mul_le_mul_left _ hp
    have hh := h y
    unfold cost at hh
    nlinarith only [hh,hy,han (g t),mul_nonneg (sq_nonneg t) (hrn (g t))]
  · exact mem_closure_of_tendsto (ht.prodMk_nhds hz) (pos.and hmin)
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-457683.lean#L364-L375 (via LTS Wiki)
theorem hasDerivAt_eval_update {ι R : Type*} [DecidableEq ι] [CommRing R]
    (p : MvPolynomial ι R) (f : R →+* ℝ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => eval₂ f (Function.update x i t) p)
      (eval₂ f x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (x i) (f a)
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [Pi.mul_def, pderiv_mul, add_comm, mul_comm] using hp.mul (hasDerivAt_id' (x i))
    · simpa [pderiv_mul, h, Function.update_of_ne, mul_comm] using hp.mul_const (x j)

noncomputable section
variable {σ : Type} [Fintype σ]

def radial (D : ℕ) (x : σ → ℝ) : ℝ := ∑ i, x i ^ (2*D+2)

lemma radial_nonneg (D : ℕ) (x : σ → ℝ) : 0 ≤ radial D x := by
  apply Finset.sum_nonneg
  intro i _
  rw [show 2*D+2 = (D+1)*2 by omega,pow_mul]
  exact sq_nonneg _

lemma radial_deriv [DecidableEq σ] (D : ℕ) (x : σ → ℝ) (j : σ) :
    HasDerivAt (fun t => radial D (Function.update x j t))
      (↑(2*D+2 : ℕ) * x j ^ (2*D+1)) (x j) := by
  let m := 2*D+2
  have h (i : σ) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => (Function.update x j t i)^m)
        (if i = j then (↑m * x j ^ (2*D+1)) else 0) (x j) := by
    split_ifs with hij
    · subst i
      simpa [m,Pi.pow_def] using (hasDerivAt_id' (x j)).pow (2*D+2)
    · simpa [Function.update_of_ne hij] using hasDerivAt_const (x j) (x i ^ m)
  simpa [radial,m] using HasDerivAt.fun_sum h

def sizeSq (x : σ → ℝ) := ∑ i, x i ^ 2

lemma coord_sq (x : σ → ℝ) (i : σ) : x i ^ 2 ≤ sizeSq x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end
end PolynomialSelection
namespace PolynomialDescent
open PolynomialSelection OMA.S_wp_hodge_conjecture
open MvPolynomial Set
noncomputable section
variable {n : ℕ}

abbrev Axes (n : ℕ) := Fin (Module.finrank ℝ (HSpace n))
abbrev Lift (n : ℕ) := Option (Axes n)
abbrev RPoly (n : ℕ) := MvPolynomial (Lift n) ℝ

def chartReal (x : HSpace n) (u : Lift n → ℝ) : HSpace n :=
  x + ∑ j : Axes n, u (some j) • Module.finBasis ℝ (HSpace n) j

lemma coord_poly (x : HSpace n) (i : Bool × Pair n) :
    ∃ a b : RPoly n, ∀ u,
      (inputs (chartReal x u) i).re = eval u a ∧
      (inputs (chartReal x u) i).im = eval u b := by
  let B := Module.finBasis ℝ (HSpace n)
  let A (j : Pair n) : RPoly n := C (x j).re +
    ∑ k : Axes n, X (some k) * C (B k j).re
  let D (j : Pair n) : RPoly n := C (x j).im +
    ∑ k : Axes n, X (some k) * C (B k j).im
  have h (u : Lift n → ℝ) (j : Pair n) :
      (chartReal x u j).re = eval u (A j) ∧ (chartReal x u j).im = eval u (D j) := by
    simp [chartReal,A,D,B,Finset.sum_apply,Complex.re_sum,Complex.im_sum]
  rcases i with ⟨_|_,j⟩
  · exact ⟨A j,D j,fun u => h u j⟩
  refine ⟨A j,-D j,?_⟩
  intro u
  simpa [inputs] using h u j

lemma eval_real_poly (x : HSpace n) (p : Poly n) :
    ∃ a b : RPoly n, ∀ u,
      (eval (inputs (chartReal x u)) p).re = eval u a ∧
      (eval (inputs (chartReal x u)) p).im = eval u b := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c.re,C c.im,by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,k⟩ := hg
    exact ⟨a+c,b+d,fun u => by simp [(h u).1,(h u).2,(k u).1,(k u).2]⟩
  | mul_X f i hf =>
    obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,k⟩ := coord_poly x i
    exact ⟨a*c-b*d,a*d+b*c,fun u => by simp [(h u).1,(h u).2,(k u).1,(k u).2]⟩

lemma energy_poly (x : HSpace n) (S : Finset (Poly n)) :
    ∃ p : RPoly n, ∀ u, eval u p = energy S (chartReal x u) := by
  choose a b h using eval_real_poly x
  refine ⟨∑ f ∈ S, (a f * a f + b f * b f),fun u => ?_⟩
  unfold energy
  rw [map_sum]
  exact Finset.sum_congr rfl fun f _ => by
    rw [Complex.sq_norm,Complex.normSq_apply,(h f u).1,(h f u).2,map_add,map_mul,map_mul]

def direction (n : ℕ) (i : Lift n) : HSpace n :=
  i.elim 0 (Module.finBasis ℝ (HSpace n))

end
end PolynomialDescent


namespace HodgeSubdivision

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-110925.lean#L11-L615 (via LTS Wiki)
-- Credit: @samuelkahessay. Adapted to rational coefficients and arbitrary topological spaces.
abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin (m + 1))

abbrev AffSimplex (m k : ℕ) := Fin (k + 1) → Δ m

abbrev AffChain (m k : ℕ) := AffSimplex m k →₀ ℚ

noncomputable def affFace {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    AffSimplex m k :=
  v ∘ i.succAbove

noncomputable def affBd (m k : ℕ) : AffChain m (k + 1) →ₗ[ℚ] AffChain m k :=
  Finsupp.lsum ℚ fun v =>
    ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • (Finsupp.lsingle (affFace i v))

@[simp]
lemma affBd_single {m k : ℕ} (v : AffSimplex m (k + 1)) (r : ℚ) :
    affBd m k (Finsupp.single v r) =
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • Finsupp.single (affFace i v) r := by
  simp [affBd]

lemma affFace_affFace {m k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 3))
    (h : i.castSucc < j) (v : AffSimplex m (k + 2)) :
    affFace i (affFace j v) = affFace (j.pred (Fin.ne_zero_of_lt h)) (affFace i.castSucc v) := by
  funext x
  simp only [affFace, Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
  have hlt : i.val < j.val := h
  split_ifs with h1 h2 h3 h4 <;>
    simp_all [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

lemma affBd_comp_affBd (m k : ℕ) : (affBd m k).comp (affBd m (k + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, affBd_single,
    map_sum, map_smul]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  let s : Fin (k + 3) × Fin (k + 2) → AffChain m k := fun p =>
    ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) • Finsupp.single (affFace p.2 (affFace p.1 v)) 1
  have hsum : (∑ i : Fin (k + 2), ∑ j : Fin (k + 3),
      ((-1 : ℚ) ^ j.val) • ((-1 : ℚ) ^ i.val) • Finsupp.single (affFace i (affFace j v)) 1) =
      ∑ p : Fin (k + 3) × Fin (k + 2), s p := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [s, mul_smul]
  rw [hsum]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 3) × Fin (k + 2) => p.2.castSucc < p.1)]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.2.castSucc < p.1), s p =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.2.castSucc < p.1), s p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp =>
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      have : p.1.pred (Fin.ne_zero_of_lt hp) ≥ p.2 := (Fin.le_pred_iff _).mpr hp
      change p.2.val ≤ (p.1.pred (Fin.ne_zero_of_lt hp)).val
      exact this
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Prod.mk.injEq] at h
      ext
      · have h1 := congr_arg Fin.val h.2
        simp only [Fin.val_pred] at h1
        have hp₁' := (Finset.mem_filter.mp hp₁).2
        have hp₂' := (Finset.mem_filter.mp hp₂).2
        have : 0 < p₁.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₁'
        have : 0 < p₂.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₂'
        omega
      · have h1 := congr_arg Fin.val h.1
        simpa [Fin.val_castSucc] using h1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      refine ⟨(q.2.succ, q.1.castPred ?_), ?_, ?_⟩
      · intro hlast
        have hq' : q.1.val ≤ q.2.val := hq
        have : q.1.val = k + 2 := by simpa [Fin.ext_iff] using hlast
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change q.1.val < q.2.val + 1
        have : q.1.val ≤ q.2.val := hq
        omega
      · ext <;> simp
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      simp only [s, affFace_affFace p.2 p.1 hlt v, ← neg_smul]
      congr 1
      have hpos : 0 < p.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
      rw [Fin.val_castSucc, hpred]
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨a, ha⟩
      rw [ha]
      simp [pow_succ]
      ring
  rw [hbij, neg_add_cancel]

noncomputable def affCone {m : ℕ} (b : Δ m) (k : ℕ) : AffChain m k →ₗ[ℚ] AffChain m (k + 1) :=
  Finsupp.lsum ℚ fun v => Finsupp.lsingle (Fin.cons b v)

@[simp]
lemma affCone_single {m : ℕ} (b : Δ m) {k : ℕ} (v : AffSimplex m k) (r : ℚ) :
    affCone b k (Finsupp.single v r) = Finsupp.single (Fin.cons b v) r := by
  simp [affCone]

lemma affFace_zero_cons {m k : ℕ} (b : Δ m) (v : AffSimplex m k) :
    affFace 0 (Fin.cons b v) = v := by
  funext x
  simp [affFace]

lemma affFace_succ_cons {m k : ℕ} (b : Δ m) (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    affFace i.succ (Fin.cons b v) = Fin.cons b (affFace i v) := by
  funext x
  refine Fin.cases ?_ ?_ x
  · simp [affFace]
  · intro y
    simp [affFace, Fin.succ_succAbove_succ]

lemma affBd_affCone_zero {m : ℕ} (b : Δ m) (v : AffSimplex m 0) :
    affBd m 0 (affCone b 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
  rw [affCone_single, affBd_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, affFace_zero_cons]
  rw [sub_eq_add_neg]
  congr 1
  congr 1
  congr 1
  funext x
  fin_cases x
  simp [affFace]

lemma affBd_affCone_succ {m : ℕ} (b : Δ m) (k : ℕ) (c : AffChain m (k + 1)) :
    affBd m (k + 1) (affCone b (k + 1) c) = c - affCone b k (affBd m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [affCone_single, affBd_single, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, affFace_zero_cons, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, affFace_succ_cons, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 1
    simp [affBd_single, map_sum]

noncomputable def bary {m k : ℕ} (v : AffSimplex m k) : Δ m :=
  ⟨fun j => ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).1 j,
    ⟨fun j => mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun i _ => (v i).2.1 j),
     by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).1 j = (k + 1 : ℝ) := by
        have hv : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).1 j = 1 := fun i => (v i).2.2
        simp [hv]
      rw [h1, inv_mul_cancel₀ (by positivity)]⟩⟩

noncomputable def affSd (m : ℕ) : ∀ k, AffChain m k →ₗ[ℚ] AffChain m k
  | 0 => LinearMap.id
  | k + 1 =>
      Finsupp.lsum ℚ fun v =>
        LinearMap.toSpanSingleton ℚ _ (affCone (bary v) k (affSd m k (affBd m k (Finsupp.single v 1))))

@[simp]
lemma affSd_zero {m : ℕ} (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma affSd_succ_single {m k : ℕ} (v : AffSimplex m (k + 1)) :
    affSd m (k + 1) (Finsupp.single v 1) =
      affCone (bary v) k (affSd m k (affBd m k (Finsupp.single v 1))) := by
  simp [affSd]

lemma affBd_affSd (m : ℕ) : ∀ k (c : AffChain m (k + 1)),
    affBd m k (affSd m (k + 1) c) = affSd m k (affBd m k c) := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [affSd_succ_single, affSd_zero, affBd_single, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg, affBd_affCone_zero]
      abel
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [affSd_succ_single, affBd_affCone_succ, ih]
      have h0 : affBd m k (affBd m (k + 1) (Finsupp.single v 1)) = 0 :=
        LinearMap.congr_fun (affBd_comp_affBd m k) (Finsupp.single v 1)
      rw [h0, map_zero, map_zero, sub_zero]

noncomputable def affH (m : ℕ) : ∀ k, AffChain m k →ₗ[ℚ] AffChain m (k + 1)
  | 0 => 0
  | k + 1 =>
      Finsupp.lsum ℚ fun v =>
        LinearMap.toSpanSingleton ℚ _
          (affCone (bary v) (k + 1)
            (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
              affH m k (affBd m k (Finsupp.single v 1))))

@[simp]
lemma affH_zero {m : ℕ} (c : AffChain m 0) : affH m 0 c = 0 := rfl

lemma affH_succ_single {m k : ℕ} (v : AffSimplex m (k + 1)) :
    affH m (k + 1) (Finsupp.single v 1) =
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affH m k (affBd m k (Finsupp.single v 1))) := by
  simp [affH]

lemma affBd_affH_succ (m : ℕ) : ∀ k (c : AffChain m (k + 1)),
    affBd m (k + 1) (affH m (k + 1) c) + affH m k (affBd m k c) =
      c - affSd m (k + 1) c := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc (affBd m 1 (affH m 1 x) + affBd m 1 (affH m 1 y)) +
            (affH m 0 (affBd m 0 x) + affH m 0 (affBd m 0 y))
          = (affBd m 1 (affH m 1 x) + affH m 0 (affBd m 0 x)) +
            (affBd m 1 (affH m 1 y) + affH m 0 (affBd m 0 y)) := by abel
        _ = (x - affSd m 1 x) + (y - affSd m 1 y) := by rw [hx, hy]
        _ = (x + y) - (affSd m 1 x + affSd m 1 y) := by abel
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1]
      simp only [map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affH_succ_single, affH_zero, sub_zero, add_zero, affBd_affCone_succ,
        map_sub, affBd_affSd, affSd_zero, sub_self, map_zero, sub_zero]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc (affBd m (k + 2) (affH m (k + 2) x) + affBd m (k + 2) (affH m (k + 2) y)) +
            (affH m (k + 1) (affBd m (k + 1) x) + affH m (k + 1) (affBd m (k + 1) y))
          = (affBd m (k + 2) (affH m (k + 2) x) + affH m (k + 1) (affBd m (k + 1) x)) +
            (affBd m (k + 2) (affH m (k + 2) y) + affH m (k + 1) (affBd m (k + 1) y)) := by abel
        _ = (x - affSd m (k + 2) x) + (y - affSd m (k + 2) y) := by rw [hx, hy]
        _ = (x + y) - (affSd m (k + 2) x + affSd m (k + 2) y) := by abel
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1]
      simp only [map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affH_succ_single, affBd_affCone_succ]
      have hbd0 : affBd m k (affBd m (k + 1) (Finsupp.single v 1)) = 0 :=
        LinearMap.congr_fun (affBd_comp_affBd m k) (Finsupp.single v 1)
      have hih := ih (affBd m (k + 1) (Finsupp.single v 1))
      rw [hbd0, map_zero, add_zero] at hih
      have hinner : affBd m (k + 1)
          (Finsupp.single v 1 - affSd m (k + 2) (Finsupp.single v 1) -
            affH m (k + 1) (affBd m (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBd_affSd, hih]
        abel
      rw [hinner, map_zero, sub_zero]
      abel

/-! ### Affine evaluation and naturality -/

noncomputable def affEval {m k : ℕ} (v : AffSimplex m k) (t : Δ k) : Δ m :=
  ⟨fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j),
     by
      rw [Finset.sum_comm]
      have : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), t.1 i * (v i).1 j = t.1 i := fun i => by
        rw [← Finset.mul_sum, (v i).2.2, mul_one]
      simp [this, t.2.2]⟩⟩

lemma continuous_affEval {m k : ℕ} (v : AffSimplex m k) : Continuous (affEval v) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

noncomputable def affEvalHom {m k : ℕ} (v : AffSimplex m k) : C(Δ k, Δ m) :=
  ⟨affEval v, continuous_affEval v⟩

lemma affEval_comp {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) (t : Δ l) :
    affEval v (affEval w t) = affEval (fun r => affEval v (w r)) t := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), (∑ r : Fin (l + 1), t.1 r * (w r).1 i) * (v i).1 j =
      ∑ r : Fin (l + 1), t.1 r * (∑ i : Fin (k + 1), (w r).1 i * (v i).1 j)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

lemma affEval_bary {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) :
    affEval v (bary w) = bary (fun r => affEval v (w r)) := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), (((l + 1 : ℝ)⁻¹) * ∑ r : Fin (l + 1), (w r).1 i) * (v i).1 j =
      ((l + 1 : ℝ)⁻¹) * ∑ r : Fin (l + 1), ∑ i : Fin (k + 1), (w r).1 i * (v i).1 j
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

noncomputable def affMapChain {m k : ℕ} (v : AffSimplex m k) (l : ℕ) :
    AffChain k l →ₗ[ℚ] AffChain m l :=
  Finsupp.lmapDomain ℚ ℚ (fun w : AffSimplex k l => fun r => affEval v (w r))

@[simp]
lemma affMapChain_single {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) (r : ℚ) :
    affMapChain v l (Finsupp.single w r) = Finsupp.single (fun x => affEval v (w x)) r := by
  simp [affMapChain]

lemma affMapChain_affBd {m k l : ℕ} (v : AffSimplex m k) (c : AffChain k (l + 1)) :
    affMapChain v l (affBd k l c) = affBd m l (affMapChain v (l + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    simp [affBd_single, map_sum, affFace, Function.comp_def]

lemma affMapChain_affCone {m k l : ℕ} (v : AffSimplex m k) (b : Δ k) (c : AffChain k l) :
    affMapChain v (l + 1) (affCone b l c) = affCone (affEval v b) l (affMapChain v l c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    rw [affCone_single, affMapChain_single, affMapChain_single, affCone_single]
    congr 1
    funext x
    refine Fin.cases ?_ ?_ x <;> simp

lemma affMapChain_affSd {m k : ℕ} (v : AffSimplex m k) :
    ∀ l (c : AffChain k l), affMapChain v l (affSd k l c) = affSd m l (affMapChain v l c) := by
  intro l
  induction l with
  | zero => intro c; simp
  | succ l ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w r =>
      have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
      rw [h1]
      simp only [map_smul]
      congr 1
      rw [affSd_succ_single, affMapChain_single, affSd_succ_single,
        affMapChain_affCone, ih, affMapChain_affBd, affMapChain_single, affEval_bary]

lemma affMapChain_affH {m k : ℕ} (v : AffSimplex m k) :
    ∀ l (c : AffChain k l), affMapChain v (l + 1) (affH k l c) = affH m l (affMapChain v l c) := by
  intro l
  induction l with
  | zero => intro c; simp
  | succ l ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w r =>
      have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
      rw [h1]
      simp only [map_smul]
      congr 1
      rw [affH_succ_single, affMapChain_single, affH_succ_single, affMapChain_affCone,
        affEval_bary]
      congr 1
      rw [map_sub, map_sub, affMapChain_single, affMapChain_affSd, ih, affMapChain_affBd,
        affMapChain_single]

/-! ### Mesh shrinking for barycentric subdivision -/

def affDiam {m k : ℕ} (v : AffSimplex m k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2)

lemma dist_le_affDiam {m k : ℕ} (v : AffSimplex m k) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma affDiam_nonneg {m k : ℕ} (v : AffSimplex m k) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

lemma affDiam_le_iff {m k : ℕ} (v : AffSimplex m k) {r : ℝ} :
    affDiam v ≤ r ↔ ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ r := by
  simp [affDiam, Finset.sup'_le_iff]

lemma affDiam_affFace_le {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    affDiam (affFace i v) ≤ affDiam v := by
  rw [affDiam_le_iff]
  intro a b
  exact dist_le_affDiam v _ _

lemma dist_bary_vertex_le {m k : ℕ} (v : AffSimplex m (k + 1)) (s : Fin (k + 2)) :
    dist (bary v) (v s) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by
  have hnonneg : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
    mul_nonneg (by positivity) (affDiam_nonneg v)
  rw [Subtype.dist_eq, dist_pi_le_iff hnonneg]
  intro a
  rw [Real.dist_eq]
  have hdiff : (bary v).1 a - (v s).1 a =
      ((k + 2 : ℝ)⁻¹) * ∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a) := by
    simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hpos : (k + 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hsum_le : |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)| ≤ (k + 1 : ℝ) * affDiam v := by
    calc |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)|
        = |∑ t ∈ Finset.univ.erase s, ((v t).1 a - (v s).1 a)| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), sub_self, zero_add]
      _ ≤ ∑ t ∈ Finset.univ.erase s, |(v t).1 a - (v s).1 a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.univ.erase s, affDiam v := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hd := dist_le_affDiam v t s
          rw [Subtype.dist_eq, dist_pi_le_iff (affDiam_nonneg v)] at hd
          simpa [Real.dist_eq] using hd a
      _ = (k + 1 : ℝ) * affDiam v := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ s)]
  calc ((k + 2 : ℝ)⁻¹) * |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)|
      ≤ ((k + 2 : ℝ)⁻¹) * ((k + 1 : ℝ) * affDiam v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity))
    _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by ring

lemma dist_le_of_mem_convexHull {m k : ℕ} (v : AffSimplex m k) (x : Δ m) {r : ℝ}
    (hvert : ∀ i : Fin (k + 1), dist x (v i) ≤ r) {y : Δ m}
    (hy : y.1 ∈ convexHull ℝ (Set.range fun i => (v i).1)) :
    dist x y ≤ r := by
  have hball : convexHull ℝ (Set.range fun i => (v i).1) ⊆ Metric.closedBall x.1 r := by
    refine convexHull_min ?_ (convex_closedBall x.1 r)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    simpa [Subtype.dist_eq] using hvert i
  rw [Subtype.dist_eq, dist_comm]
  exact Metric.mem_closedBall.mp (hball hy)

lemma bary_mem_convexHull {m k : ℕ} (v : AffSimplex m k) :
    (bary v).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
  have hpos : (0 : ℝ) < ∑ _i : Fin (k + 1), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    positivity
  have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
    (w := fun _ : Fin (k + 1) => (1 : ℝ)) (z := fun i => (v i).1)
    (fun _ _ => zero_le_one) hpos (fun i _ => Set.mem_range_self i)
  convert hcm using 1
  funext a
  simp [bary, Finset.centerMass, Finset.sum_apply]

lemma support_finset_sum_subset {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) [DecidableEq α] :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union_right ih)

lemma affSd_support_mesh (m : ℕ) :
    ∀ k (v : AffSimplex m k) (w : AffSimplex m k),
      w ∈ (affSd m k (Finsupp.single v 1)).support →
        (∀ i : Fin (k + 1), (w i).1 ∈ convexHull ℝ (Set.range fun j => (v j).1)) ∧
        affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam v := by
  classical
  intro k
  induction k with
  | zero =>
    intro v w hw
    rw [affSd_zero, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    refine ⟨fun i => subset_convexHull _ _ (Set.mem_range_self i), ?_⟩
    rw [affDiam_le_iff]
    intro i j
    fin_cases i; fin_cases j
    simp
  | succ k ih =>
    intro v w hw
    rw [affSd_succ_single, affBd_single, map_sum, map_sum] at hw
    have hmem := Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hw)
    rcases hmem with ⟨r, _, hwr⟩
    simp only [map_smul] at hwr
    have hwr' := Finsupp.support_smul hwr
    have hcone_supp : ∀ c : AffChain m k, w ∈ (affCone (bary v) k c).support →
        ∃ w' ∈ c.support, w = Fin.cons (bary v) w' := by
      intro c hc
      have hc' : c = ∑ x ∈ c.support, Finsupp.single x (c x) := (Finsupp.sum_single c).symm
      rw [hc', map_sum] at hc
      rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hc) with ⟨w', hw', hww'⟩
      rw [affCone_single] at hww'
      have hcw' : c w' ≠ 0 := Finsupp.mem_support_iff.mp hw'
      rw [Finsupp.support_single _ hcw', Finset.mem_singleton] at hww'
      exact ⟨w', hw', hww'⟩
    rcases hcone_supp _ hwr' with ⟨w', hw', rfl⟩
    rcases ih (affFace r v) w' hw' with ⟨hconv', hdiam'⟩
    have hsub : convexHull ℝ (Set.range fun j => (affFace r v j).1) ⊆
        convexHull ℝ (Set.range fun j => (v j).1) :=
      convexHull_mono (by rintro _ ⟨j, rfl⟩; exact Set.mem_range_self (r.succAbove j))
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · exact bary_mem_convexHull v
      · intro i'
        exact hsub (hconv' i')
    · rw [affDiam_le_iff]
      intro i j
      have hnonneg : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
        mul_nonneg (by positivity) (affDiam_nonneg v)
      have hratio : ((k : ℝ) / (k + 1 : ℝ)) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcast : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = (k + 1 : ℝ) / (k + 2 : ℝ) := by
        push_cast; ring
      rw [hcast]
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simpa using hnonneg
      · intro j'
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact dist_le_of_mem_convexHull v (bary v)
          (fun s => dist_bary_vertex_le v s) (hsub (hconv' j'))
      · intro i'
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        exact dist_le_of_mem_convexHull v (bary v)
          (fun s => dist_bary_vertex_le v s) (hsub (hconv' i'))
      · intro i' j'
        simp only [Fin.cons_succ]
        calc dist (w' j') (w' i') ≤ affDiam w' := dist_le_affDiam w' j' i'
          _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam (affFace r v) := hdiam'
          _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
            mul_le_mul hratio (affDiam_affFace_le r v) (affDiam_nonneg _) (by positivity)

lemma affSd_iter_diam (m k : ℕ) :
    ∀ M (v : AffSimplex m k) (w : AffSimplex m k),
      w ∈ ((affSd m k)^[M] (Finsupp.single v 1)).support →
        affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ M * affDiam v := by
  classical
  intro M
  induction M with
  | zero =>
    intro v w hw
    simp only [Function.iterate_zero, id_eq, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hw
    subst hw
    simp
  | succ M ih =>
    intro v w hw
    rw [Function.iterate_succ_apply'] at hw
    set c := (affSd m k)^[M] (Finsupp.single v 1)
    have hc : c = ∑ u ∈ c.support, (c u) • Finsupp.single u 1 := by
      conv_lhs => rw [← Finsupp.sum_single c]
      refine Finset.sum_congr rfl fun u _ => by simp
    rw [hc, map_sum] at hw
    rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hw) with ⟨u, hu, hwu⟩
    rw [map_smul] at hwu
    have hwu' := Finsupp.support_smul hwu
    have hstep := (affSd_support_mesh m k u w hwu').2
    have hprev := ih v u hu
    calc affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam u := hstep
      _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ M * affDiam v) :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = ((k : ℝ) / (k + 1 : ℝ)) ^ (M + 1) * affDiam v := by ring

lemma affEval_dist_le_affDiam {m k : ℕ} (v : AffSimplex m k) (t₁ t₂ : Δ k) :
    dist (affEval v t₁) (affEval v t₂) ≤ affDiam v := by
  have h1 : (affEval v t₁).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
    have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
      (w := fun i : Fin (k + 1) => t₁.1 i) (z := fun i => (v i).1)
      (fun i _ => t₁.2.1 i) (by rw [t₁.2.2]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    convert hcm using 1
    funext a
    simp [affEval, Finset.centerMass, t₁.2.2, Finset.sum_apply]
  have h2 : (affEval v t₂).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
    have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
      (w := fun i : Fin (k + 1) => t₂.1 i) (z := fun i => (v i).1)
      (fun i _ => t₂.2.1 i) (by rw [t₂.2.2]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    convert hcm using 1
    funext a
    simp [affEval, Finset.centerMass, t₂.2.2, Finset.sum_apply]
  refine dist_le_of_mem_convexHull v (affEval v t₁) (fun j => ?_) h2
  rw [dist_comm]
  exact dist_le_of_mem_convexHull v (v j) (fun i => dist_le_affDiam v j i) h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-110925.lean#L633-L657 (via LTS Wiki)
-- Credit: @samuelkahessay. Adapted to rational coefficients and arbitrary topological spaces.
noncomputable def iotaAff (k : ℕ) : AffSimplex k k :=
  fun i => stdSimplex.vertex i

lemma affEval_iotaAff {k : ℕ} (t : Δ k) : affEval (iotaAff k) t = t := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), t.1 i * ((Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j) = t.1 j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma affEval_affFace_iotaAff {k : ℕ} (i : Fin (k + 2)) (t : Δ k) :
    affEval (affFace i (iotaAff (k + 1))) t = stdSimplex.map i.succAbove t := by
  apply Subtype.ext
  funext a
  change ∑ j : Fin (k + 1), t.1 j * ((Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) a) =
      (FunOnFinite.linearMap ℝ ℝ i.succAbove t.1) a
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.succAbove j = a
  · simp [h]
  · simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-110925.lean#L748-L753 (via LTS Wiki)
-- Credit: @samuelkahessay. Adapted to rational coefficients and arbitrary topological spaces.
noncomputable def singBdF (X : Type) [TopologicalSpace X] (k : ℕ) :
    (C(Δ (k + 1), X) →₀ ℚ) →ₗ[ℚ] (C(Δ k, X) →₀ ℚ) :=
  Finsupp.lsum ℚ fun σ =>
    ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) •
      Finsupp.lsingle (σ.comp (affEvalHom (affFace i (iotaAff (k + 1)))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-110925.lean#L830-L1012 (via LTS Wiki)
-- Credit: @samuelkahessay. Adapted to rational coefficients and arbitrary topological spaces.
noncomputable def pushAff {X : Type} [TopologicalSpace X] {m k : ℕ} (σ : C(Δ m, X)) :
    AffChain m k →ₗ[ℚ] (C(Δ k, X) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun v : AffSimplex m k => σ.comp (affEvalHom v))

@[simp]
lemma pushAff_single {X : Type} [TopologicalSpace X] {m k : ℕ} (σ : C(Δ m, X)) (v : AffSimplex m k) (r : ℚ) :
    pushAff σ (Finsupp.single v r) = Finsupp.single (σ.comp (affEvalHom v)) r := by
  simp [pushAff]

lemma pushAff_affMapChain {X : Type} [TopologicalSpace X] {m k l : ℕ} (σ : C(Δ m, X))
    (v : AffSimplex m k) (c : AffChain k l) :
    pushAff (σ.comp (affEvalHom v)) c = pushAff σ (affMapChain v l c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    simp only [pushAff_single, affMapChain_single]
    congr 1
    ext t
    simp [affEvalHom, affEval_comp]

lemma pushAff_affBd {X : Type} [TopologicalSpace X] {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m (k + 1)) :
    pushAff σ (affBd m k c) = singBdF X k (pushAff σ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    rw [affBd_single, map_sum, pushAff_single]
    simp only [singBdF, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply, map_smul, pushAff_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext t
    change σ (affEval (affFace i v) t) =
      σ (affEval v (affEval (affFace i (iotaAff (k + 1))) t))
    congr 1
    rw [affEval_comp]
    congr 1
    funext j
    simp [affFace, iotaAff, affEval]
    apply Subtype.ext
    funext a
    change (v (i.succAbove j)).1 a =
      ∑ r : Fin (k + 2), ((Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) r) * (v r).1 a
    rw [Finset.sum_eq_single (i.succAbove j)]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Barycentric subdivision on Finsupp singular chains. -/
noncomputable def sdF (X : Type) [TopologicalSpace X] (k : ℕ) :
    (C(Δ k, X) →₀ ℚ) →ₗ[ℚ] (C(Δ k, X) →₀ ℚ) :=
  Finsupp.lsum ℚ fun σ =>
    LinearMap.toSpanSingleton ℚ _ (pushAff σ (affSd k k (Finsupp.single (iotaAff k) 1)))

@[simp]
lemma sdF_single (X : Type) [TopologicalSpace X] (k : ℕ) (σ : C(Δ k, X)) :
    sdF X k (Finsupp.single σ 1) = pushAff σ (affSd k k (Finsupp.single (iotaAff k) 1)) := by
  simp [sdF]

lemma sdF_pushAff {X : Type} [TopologicalSpace X] {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m k) :
    sdF X k (pushAff σ c) = pushAff σ (affSd m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    rw [pushAff_single, sdF_single, pushAff_affMapChain, affMapChain_affSd, affMapChain_single]
    congr 1
    congr 1
    congr 1
    funext j
    apply Subtype.ext
    funext a
    change ∑ i : Fin (k + 1), ((Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i) * (v i).1 a = (v j).1 a
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma sdF_iter_single (X : Type) [TopologicalSpace X] (k : ℕ) :
    ∀ M (σ : C(Δ k, X)),
      (sdF X k)^[M] (Finsupp.single σ 1) =
        pushAff σ ((affSd k k)^[M] (Finsupp.single (iotaAff k) 1)) := by
  intro M
  induction M with
  | zero =>
    intro σ
    simp only [Function.iterate_zero, id_eq, pushAff_single]
    congr 1
    ext t
    simp [affEvalHom, affEval_iotaAff]
  | succ M ih =>
    intro σ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sdF_pushAff]

lemma singBdF_sdF (X : Type) [TopologicalSpace X] (k : ℕ) (c : C(Δ (k + 1), X) →₀ ℚ) :
    singBdF X k (sdF X (k + 1) c) = sdF X k (singBdF X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    have hσ : Finsupp.single σ 1 = pushAff σ (Finsupp.single (iotaAff (k + 1)) 1) := by
      rw [pushAff_single]
      congr 1
      ext t
      simp [affEvalHom, affEval_iotaAff]
    conv_lhs => rw [hσ]
    conv_rhs => rw [hσ]
    rw [sdF_pushAff, ← pushAff_affBd, affBd_affSd, ← pushAff_affBd, sdF_pushAff]

/-- Chain homotopy operator T on Finsupp singular chains. -/
noncomputable def hF (X : Type) [TopologicalSpace X] (k : ℕ) :
    (C(Δ k, X) →₀ ℚ) →ₗ[ℚ] (C(Δ (k + 1), X) →₀ ℚ) :=
  Finsupp.lsum ℚ fun σ =>
    LinearMap.toSpanSingleton ℚ _ (pushAff σ (affH k k (Finsupp.single (iotaAff k) 1)))

@[simp]
lemma hF_single (X : Type) [TopologicalSpace X] (k : ℕ) (σ : C(Δ k, X)) :
    hF X k (Finsupp.single σ 1) = pushAff σ (affH k k (Finsupp.single (iotaAff k) 1)) := by
  simp [hF]

lemma hF_pushAff {X : Type} [TopologicalSpace X] {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m k) :
    hF X k (pushAff σ c) = pushAff σ (affH m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_smul]
    congr 1
    rw [pushAff_single, hF_single, pushAff_affMapChain, affMapChain_affH, affMapChain_single]
    congr 1
    congr 1
    congr 1
    funext j
    apply Subtype.ext
    funext a
    change ∑ i : Fin (k + 1), ((Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i) * (v i).1 a = (v j).1 a
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma singBdF_hF_succ (X : Type) [TopologicalSpace X] (k : ℕ) (c : C(Δ (k + 1), X) →₀ ℚ) :
    singBdF X (k + 1) (hF X (k + 1) c) + hF X k (singBdF X k c) = c - sdF X (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc (singBdF X (k + 1) (hF X (k + 1) x) + singBdF X (k + 1) (hF X (k + 1) y)) +
          (hF X k (singBdF X k x) + hF X k (singBdF X k y))
        = (singBdF X (k + 1) (hF X (k + 1) x) + hF X k (singBdF X k x)) +
          (singBdF X (k + 1) (hF X (k + 1) y) + hF X k (singBdF X k y)) := by abel
      _ = (x - sdF X (k + 1) x) + (y - sdF X (k + 1) y) := by rw [hx, hy]
      _ = (x + y) - (sdF X (k + 1) x + sdF X (k + 1) y) := by abel
  | single σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [h1]
    simp only [map_smul, ← smul_add, ← smul_sub]
    congr 1
    have hσ : Finsupp.single σ 1 = pushAff σ (Finsupp.single (iotaAff (k + 1)) 1) := by
      rw [pushAff_single]
      congr 1
      ext t
      simp [affEvalHom, affEval_iotaAff]
    conv_lhs => rw [hσ]
    conv_rhs => rw [hσ]
    rw [hF_pushAff, ← pushAff_affBd, ← pushAff_affBd, hF_pushAff, sdF_pushAff,
      ← map_add, affBd_affH_succ, map_sub]

end HodgeSubdivision


namespace HodgeSubdivision
open OMA.S_wp_hodge_conjecture HodgeSupport Incidence
open Set Filter Topology
noncomputable section
variable {E : Type} [TopologicalSpace E] {r : ℕ} {X : Set E}

lemma bd_eq (c : Chain (r+1) E) : singBdF E r c = boundary r c := by
  apply extend_at_basis
  intro s _
  rw [boundary_single]
  simp only [singBdF,Finsupp.lsum_single,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.lsingle_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : s.comp (affEvalHom (affFace i (iotaAff (r+1)))) = simplexFace s i := by
    ext t
    simp [simplexFace,affEvalHom,affEval_affFace_iotaAff]
  rw [he]

lemma support_linear {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ)
    (b : B) (h : f c b ≠ 0) : ∃ a, c a ≠ 0 ∧ f (Finsupp.single a 1) b ≠ 0 := by
  classical
  have hc : c = ∑ a ∈ c.support, c a • Finsupp.single a 1 := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  by_contra! hn
  apply h
  rw [hc,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [map_smul,Finsupp.smul_apply,hn a (Finsupp.mem_support_iff.mp ha),smul_zero]

lemma from_push {m : ℕ} {s : Simplex m E} {c : AffChain m r} {t : Simplex r E}
    (h : pushAff s c t ≠ 0) : ∃ v ∈ c.support, s.comp (affEvalHom v) = t := by
  classical
  obtain ⟨v,hv,he⟩ := support_linear (pushAff s) c t h
  rw [pushAff_single] at he
  exact ⟨v,Finsupp.mem_support_iff.mpr hv,
    Classical.byContradiction fun hne => he (Finsupp.single_eq_of_ne (Ne.symm hne))⟩

lemma homotopy_small (c : Chain (r+1) E) (hc : ChainIn X c) (hz : IsCycle c) (N : ℕ) :
    let a := (sdF E (r+1))^[N] c
    ChainIn X a ∧ IsCycle a ∧
    ∃ b : Chain (r+2) E, ChainIn X b ∧ boundary (r+1) b = c - a := by
  induction N with
  | zero => exact ⟨hc,hz,0,(chainsIn X _).zero_mem,by simp⟩
  | succ n ih =>
    let a := (sdF E (r+1))^[n] c
    obtain ⟨ha,hcy,b,hb,hb'⟩ := ih
    change boundary r a = 0 at hcy
    simp only [Function.iterate_succ_apply']
    refine ⟨?_,?_,b + hF E (r+1) a,?_,?_⟩
    · intro t ht
      obtain ⟨s,hs,h⟩ := support_linear (sdF E (r+1)) a t ht
      rw [sdF_single] at h
      obtain ⟨v,_,rfl⟩ := from_push h
      exact fun u => ha s hs _
    · change boundary r (sdF E (r+1) a) = 0
      rw [← bd_eq, singBdF_sdF,bd_eq,hcy,map_zero]
    · apply (chainsIn X _).add_mem hb
      intro t ht
      obtain ⟨s,hs,h⟩ := support_linear (hF E (r+1)) a t ht
      rw [hF_single] at h
      obtain ⟨v,_,rfl⟩ := from_push h
      exact fun u => ha s hs _
    · have he := singBdF_hF_succ E r a
      rw [bd_eq,bd_eq,hcy,map_zero,add_zero] at he
      change boundary (r+1) b = c - a at hb'
      rw [map_add,hb',he,sub_add_sub_cancel]

end
noncomputable section
variable {E : Type} [MetricSpace E] {r : ℕ} {X : Set E}

def Fine (δ : ℝ) (s : Simplex r E) : Prop := ∀ u v, dist (s u) (s v) < δ

lemma eventually_fine (s : Simplex r E) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : Simplex r E,
      (sdF E r)^[N] (Finsupp.single s 1) t ≠ 0 → Fine δ t := by
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous s.continuous) δ hd
  have hlim : Tendsto (fun m : ℕ => ((r:ℝ)/(r+1))^m * affDiam (iotaAff r)) atTop (𝓝 0) := by
    have hlt : (r:ℝ)/(r+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const
      (affDiam (iotaAff r))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
  intro t ht
  rw [sdF_iter_single] at ht
  obtain ⟨w,hw,rfl⟩ := from_push ht
  intro u v
  exact h (((affEval_dist_le_affDiam w u v).trans (affSd_iter_diam _ _ _ _ _ hw)).trans_lt hN)

lemma fine_cycle (c : Chain r E) (hc : ChainIn X c) (hz : IsCycle c) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : Chain r E, ChainIn X a ∧ IsCycle a ∧ (∀ s, a s ≠ 0 → Fine δ s) ∧
      ∃ b : Chain (r+1) E, ChainIn X b ∧ boundary r b = c - a := by
  cases r with
  | zero =>
    refine ⟨c,hc,hz,?_,0,(chainsIn X _).zero_mem,by simp⟩
    intro s _ u v
    have huv : u = v := by
      have h (w : BarySimplex 0) : w.val 0 = 1 := by simpa using w.property.2
      exact Subtype.ext (funext fun i => by rw [show i = 0 by omega,h,h])
    rwa [huv,dist_self]
  | succ k =>
    obtain ⟨N,hN⟩ := (c.support.eventually_all.mpr (fun s _ => eventually_fine s hd)).exists
    obtain ⟨ha,hcy,hb⟩ := homotopy_small c hc hz N
    refine ⟨_,ha,hcy,?_,hb⟩
    intro t ht
    let T : Module.End ℚ (Chain (k+1) E) := sdF E (k+1)
    change T^[N] c t ≠ 0 at ht
    rw [← Module.End.pow_apply] at ht
    obtain ⟨s,hs,h⟩ := support_linear (T^N) c t ht
    rw [Module.End.pow_apply] at h
    exact hN s (Finsupp.mem_support_iff.mpr hs) t h

end
end HodgeSubdivision


namespace HodgeSubdivision
open OMA.S_wp_hodge_conjecture HodgeSupport Incidence
open Set Filter Topology
noncomputable section

lemma moving_vertices {E : Type} [TopologicalSpace E] {X : Set E} {r : ℕ}
    (H : ∀ p, Simplex p E → C(BarySimplex 1 × BarySimplex p, E))
    (hface : ∀ (p : ℕ) (s : Simplex (p+1) E) (j : Fin (p+2)) t u,
      H (p+1) s (t,_root_.stdSimplex.map j.succAbove u) = H p (simplexFace s j) (t,u))
    (c : Chain r E) (hcy : IsCycle c)
    (hx : ∀ s, c s ≠ 0 → ∀ t u, H r s (t,u) ∈ X)
    (h₁ : ∀ s, c s ≠ 0 → ∀ u, H r s (_root_.stdSimplex.vertex 1,u) = s u) :
    ∃ b : Chain (r+1) E, ChainIn X b ∧ boundary r b = c -
      Finsupp.linearCombination ℚ (fun s : Simplex r E =>
        Finsupp.single (⟨fun u => H r s (_root_.stdSimplex.vertex 0,u),
          (H r s).continuous.comp (continuous_const.prodMk continuous_id)⟩ : Simplex r E) 1) c := by
  classical
  let e (p : ℕ) (s : Simplex p E) : Simplex p E := ⟨fun u => H p s (_root_.stdSimplex.vertex 0,u),
    (H p s).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T := fun p => Finsupp.linearCombination ℚ
    (fun s : Simplex p E => Finsupp.single (e p s) (1 : ℚ))
  let h := fun (p j : ℕ) (i : Fin (p + 1)) => if i.val < j then (0 : Fin 2) else 1
  let M := fun (p : ℕ) (s : Simplex p E) (j : ℕ) =>
    (⟨fun t => H p s (_root_.stdSimplex.map (h p j) t, t),
      (H p s).continuous.comp ((_root_.stdSimplex.continuous_map _).prodMk continuous_id)⟩ :
        Simplex p E)
  let P := fun (p : ℕ) (s : Simplex p E) (i : Fin (p + 1)) =>
    (⟨fun t => H p s (_root_.stdSimplex.map (h (p+1) (i.val+1)) t,
        _root_.stdSimplex.map i.predAbove t),
      (H p s).continuous.comp ((_root_.stdSimplex.continuous_map _).prodMk
        (_root_.stdSimplex.continuous_map _))⟩ : Simplex (p+1) E)
  let B := fun p => Finsupp.linearCombination ℚ (fun s : Simplex p E =>
    ∑ i : Fin (p + 1), ((-1 : ℚ) ^ i.val) • Finsupp.single (P p s i) (1 : ℚ))
  have spec (p : ℕ) (s : Simplex p E) (i : Fin (p + 1)) :
      simplexFace (P p s i) i.castSucc = M p s i.val ∧
      simplexFace (P p s i) i.succ = M p s (i.val + 1) := by
    obtain ⟨ha,hb,hd,he⟩ := special_faces i
    constructor
    · apply ContinuousMap.ext
      intro t
      change H p s (_root_.stdSimplex.map (h (p+1) (i.val+1))
        (_root_.stdSimplex.map i.castSucc.succAbove t),
        _root_.stdSimplex.map i.predAbove (_root_.stdSimplex.map i.castSucc.succAbove t)) = _
      rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply, ha,
        _root_.stdSimplex.map_id_apply, show h (p+1) (i.val+1) ∘ i.castSucc.succAbove =
          h p i.val from hd]
      rfl
    · apply ContinuousMap.ext
      intro t
      change H p s (_root_.stdSimplex.map (h (p+1) (i.val+1))
        (_root_.stdSimplex.map i.succ.succAbove t),
        _root_.stdSimplex.map i.predAbove (_root_.stdSimplex.map i.succ.succAbove t)) = _
      rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply, hb,
        _root_.stdSimplex.map_id_apply, show h (p+1) (i.val+1) ∘ i.succ.succAbove =
          h p (i.val+1) from he]
      rfl
  have side (p : ℕ) (s : Simplex (p+1) E) (i : Fin (p + 2)) (j : Fin (p + 1)) :
      simplexFace (P (p+1) s i) (i.castSucc.succAbove (i.succAbove j)) =
        P p (simplexFace s (i.succAbove j)) (j.predAbove i) := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨ha,hb⟩ := collapsed_face i j
    simp only [simplexFace, P, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply, ha]
    rw [show h (p+2) (i.val+1) ∘ (i.castSucc.succAbove (i.succAbove j)).succAbove =
      h (p+1) ((j.predAbove i).val+1) from hb]
    rw [← _root_.stdSimplex.map_comp_apply]
    exact hface p s (i.succAbove j) _ _
  have ends (p : ℕ) (s : Simplex p E) (hs : ∀ t, H p s (_root_.stdSimplex.vertex 1,t) = s t) :
      M p s 0 = s ∧ M p s (p+1) = e p s := by
    constructor
    · apply ContinuousMap.ext
      intro t
      change H p s (_root_.stdSimplex.map (h p 0) t, t) = s t
      rw [show h p 0 = fun _ => 1 from funext fun i => if_neg (Nat.not_lt_zero _),
        constant_time, hs t]
    · apply ContinuousMap.ext
      intro t
      change H p s (_root_.stdSimplex.map (h p (p+1)) t, t) = _
      rw [show h p (p+1) = fun _ => 0 from funext fun i => if_pos i.isLt, constant_time]
      rfl
  refine ⟨B r c, ?_, ?_⟩
  · refine supported_extension c _ fun s hs => supported_sum _ _ fun i _ => ?_
    rw [Finsupp.smul_single]
    exact supported_single (fun t => hx s hs _ _) _
  · cases r with
    | zero =>
      change ((boundary 0).comp (B 0)) c = ((LinearMap.id : Chain 0 E →ₗ[ℚ] Chain 0 E) - T 0) c
      apply extend_at_basis
      intro s hs
      obtain ⟨ha,hb⟩ := ends 0 s (h₁ s hs)
      obtain ⟨hd,he⟩ := spec 0 s 0
      change simplexFace (P 0 s 0) 0 = M 0 s 0 at hd
      change simplexFace (P 0 s 0) 1 = M 0 s 1 at he
      simp [B, T, Finsupp.linearCombination_single, boundary_single, Fin.sum_univ_two,
        hd, he, ha, hb, sub_eq_add_neg]
    | succ p =>
      have eq : ((boundary (p+1)).comp (B (p+1)) + (B p).comp (boundary p)) c =
          ((LinearMap.id : Chain (p+1) E →ₗ[ℚ] Chain (p+1) E) - T (p+1)) c := by
        apply extend_at_basis
        intro s hs
        obtain ⟨ha,hb⟩ := ends (p+1) s (h₁ s hs)
        have heq := prism_sum (r := p+1) (A := Chain (p+1) E)
          (fun i j => Finsupp.single (simplexFace (P (p+1) s i) j) 1)
          (fun j => Finsupp.single (M (p+1) s j) 1)
          (fun j i => Finsupp.single (P p (simplexFace s j) i) 1)
          (fun i => by rw [(spec _ _ i).1]) (fun i => by rw [(spec _ _ i).2])
          (fun i j => by rw [side])
        rw [ha, hb] at heq
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, B, T, Finsupp.linearCombination_single, one_smul,
          boundary_single, map_sum, map_smul, Finset.smul_sum, smul_smul, one_mul, ← pow_add]
        exact heq
      change boundary p c = 0 at hcy
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hcy, map_zero, add_zero] using eq
end
end HodgeSubdivision
namespace HodgeSubdivision
open OMA.S_wp_hodge_conjecture HodgeSupport Incidence
open Set Filter Metric Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {X U : Set E}

def blend (w : Fin (r+1) → E) : Simplex r E :=
  ⟨fun u => ∑ i, u.val i • w i, continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

def snap (f : E → E) (s : Simplex r E) : Simplex r E :=
  blend (fun i => f (s (_root_.stdSimplex.vertex i)))

lemma snap_face (f : E → E) (s : Simplex (r+1) E) (j : Fin (r+2)) (u : BarySimplex r) :
    snap f s (_root_.stdSimplex.map j.succAbove u) = snap f (simplexFace s j) u := by
  let w (i : Fin (r+2)) := f (s (_root_.stdSimplex.vertex i))
  change (∑ i, (FunOnFinite.linearMap ℝ ℝ j.succAbove u.val i) • w i) =
    ∑ i, u.val i • f (s (_root_.stdSimplex.map j.succAbove (_root_.stdSimplex.vertex i)))
  simp_rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter,Finset.sum_smul,
    _root_.stdSimplex.map_vertex]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [ite_smul,w]

lemma near_snap {δ : ℝ} (f : E → E) (hf : ∀ x ∈ X, dist (f x) x < δ)
    (s : Simplex r E) (hx : ∀ u, s u ∈ X) (hs : Fine δ s) (u : BarySimplex r) :
    dist (snap f s u) (s u) ≤ 2*δ := by
  let w (i : Fin (r+1)) := f (s (_root_.stdSimplex.vertex i))
  have hw (i) : ‖w i - s u‖ ≤ 2*δ := by
    rw [← dist_eq_norm]
    let v : BarySimplex r := _root_.stdSimplex.vertex i
    exact (dist_triangle _ (s v) _).trans (by
      change dist (f (s v)) (s v) + dist (s v) (s u) ≤ _
      linarith [hf _ (hx v),hs v u])
  rw [dist_eq_norm]
  have he : snap f s u - s u = ∑ i, u.val i • (w i - s u) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,u.property.2,one_smul]
    rfl
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, u.val i * (2*δ) := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.property.1 i)]
      exact mul_le_mul_of_nonneg_left (hw i) (u.property.1 i)
    _ = _ := by rw [← Finset.sum_mul,u.property.2,one_mul]

def slide (R : C(E,E)) (f : E → E) (p : ℕ) (s : Simplex p E) :
    C(BarySimplex 1 × BarySimplex p, E) :=
  ⟨fun z => R (s z.2 + z.1.val 0 • (snap f s z.2 - s z.2)),
    R.continuous.comp ((s.continuous.comp continuous_snd).add
      (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).smul
        (((snap f s).continuous.comp continuous_snd).sub (s.continuous.comp continuous_snd))))⟩

lemma slide_face (R : C(E,E)) (f : E → E) (p : ℕ)
    (s : Simplex (p+1) E) (j : Fin (p+2)) t u :
    slide R f (p+1) s (t,_root_.stdSimplex.map j.succAbove u) =
    slide R f p (simplexFace s j) (t,u) := by
  simp only [slide, ContinuousMap.coe_mk,snap_face]
  rfl

lemma thin_slide {ρ : ℝ} (hρ : 0 < ρ) (hU : thickening ρ X ⊆ U)
    (R : C(E,E)) (hr : ∀ z ∈ U, R z ∈ X) (f : E → E)
    (hf : ∀ x ∈ X, dist (f x) x < ρ/3) (s : Simplex r E)
    (hx : ∀ u, s u ∈ X) (hs : Fine (ρ/3) s) (t : BarySimplex 1) (u : BarySimplex r) :
    slide R f r s (t,u) ∈ X := by
  have ht : t.val 0 ≤ 1 := by
    have h := t.property.2
    rw [Fin.sum_univ_two] at h
    exact (le_add_of_nonneg_right (t.property.1 1)).trans_eq h
  apply hr
  apply hU
  apply mem_thickening_iff.mpr
  refine ⟨s u,hx u,?_⟩
  change dist (s u + t.val 0 • (snap f s u - s u)) (s u) < ρ
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (t.property.1 0),
    ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg ht).trans_lt
    ((near_snap f hf s hx hs u).trans_lt (by linarith))

end
end HodgeSubdivision


namespace NormalSelection
open Set Filter Topology
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma local_inj [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {A : E →L[ℝ] F} {x : E} (h : HasStrictFDerivAt f A x)
    (ha : Function.Injective A) : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨b,hb⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let T := b.toContinuousLinearMap
  have ht : T.comp A = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun y => LinearMap.congr_fun hb y)
  have hd := T.hasStrictFDerivAt.comp x h
  rw [ht] at hd
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := hd.toOpenPartialHomeomorph _
  have he : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source,e.open_source.mem_nhds he,?_⟩
  exact fun a ha' b hb' hab => e.injOn ha' hb' (congrArg T hab)

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def normal (B : Form E) (f : F → E) (p : F × E) :=
  ((B (f p.1 - p.2)).comp (fderiv ℝ f p.1),p.2)

lemma normal_inj [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : Form E) (hB : ∀ v, B v v = 0 → v = 0)
    (f : F → E) (u : F) (hf : ContDiffAt ℝ 2 f u) (hi : Function.Injective (fderiv ℝ f u)) :
    ∃ U ∈ 𝓝 (u,f u), InjOn (normal B f) U := by
  have h1 := hf.hasStrictFDerivAt (by norm_num)
  have h2 := (hf.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (by norm_num)
  have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (u,f u))
  have hsnd := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (u,f u))
  have hc := B.hasStrictFDerivAt.comp (u,f u) ((h1.comp (u,f u) hfst).sub hsnd)
  have hd := (hc.clm_comp (h2.comp (u,f u) hfst)).prodMk hsnd
  apply local_inj hd
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ he
  have h : b = 0 := congrArg Prod.snd he
  subst b
  have hg := congrArg (fun p => p.1 a) he
  simp [ContinuousLinearMap.compL_apply] at hg
  have hz : fderiv ℝ f u a = 0 := hB _ hg
  exact Prod.ext (hi (hz.trans (map_zero _).symm)) rfl

lemma critical (B : Form E) (hB : ∀ v w, B v w = B w v) (f : F → E)
    (u : F) (y : E) (hf : DifferentiableAt ℝ f u)
    (hm : IsLocalMin (fun t => B (f t - y) (f t - y)) u) :
    normal B f (u,y) = (0,y) := by
  have h := hf.hasFDerivAt.sub_const y
  have he := hm.hasFDerivAt_eq_zero ((B.hasFDerivAt.comp u h).clm_apply h)
  refine Prod.ext (ContinuousLinearMap.ext fun a => ?_) rfl
  have ha := congrArg (fun L : F →L[ℝ] ℝ => L a) he
  change B (f u - y) (fderiv ℝ f u a) = 0
  change B (f u - y) (fderiv ℝ f u a) + B (fderiv ℝ f u a) (f u - y) = 0 at ha
  linarith only [ha, hB (f u-y) (fderiv ℝ f u a)]

variable {X : Set E}

def Best (B : Form E) (X : Set E) (y : E) (x : X) :=
  ∀ v ∈ X, B (x.val-y) (x.val-y) ≤ B (v-y) (v-y)

lemma best_closed (B : Form E) (X : Set E) :
    IsClosed {p : X × E | Best B X p.2 p.1} := by
  simp only [Best,ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

lemma best_self (B : Form E) (hB : ∀ v, 0 ≤ B v v) (x : X) : Best B X x.val x := by
  intro v _
  simpa using hB (v-x.val)

lemma near_best (hX : IsCompact X) (B : Form E) (x : X) (y : E)
    (hn : ∀ w : X, Best B X y w → w = x)
    {U : Set (X × E)} (ho : IsOpen U) (hu : (x,y) ∈ U) :
    ∀ᶠ z in 𝓝 y, ∀ w : X, Best B X z w → (w,z) ∈ U := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let K := {p : X × E | Best B X p.2 p.1} ∩ Uᶜ
  have hc : IsClosed (Prod.snd '' K) :=
    isClosedMap_snd_of_compactSpace _ ((best_closed B X).inter ho.isClosed_compl)
  have he : y ∈ (Prod.snd '' K)ᶜ := by
    rintro ⟨⟨w,y⟩,⟨hw,h⟩,rfl⟩
    exact h (show (w,y) ∈ U by rw [hn w hw];exact hu)
  filter_upwards [hc.isOpen_compl.mem_nhds he] with z hz w hw
  exact not_not.mp fun h => hz ⟨(w,z),⟨hw,h⟩,rfl⟩

def Patches (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Set E) :=
  ∀ x : X, ∃ (f : F → E) (h : X → F),
    ContinuousAt h x ∧ (∀ᶠ w in 𝓝 x, f (h w) = w.val) ∧
    (∀ᶠ u in 𝓝 (h x), f u ∈ X) ∧ ContDiffAt ℝ 2 f (h x) ∧
    Function.Injective (fderiv ℝ f (h x))

def UniqueBest (B : Form E) (X : Set E) :=
  {y | ∀ a b : X, Best B X y a → Best B X y b → a = b}

lemma unique_near [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hX : IsCompact X) (hc : Patches F X)
    (B : Form E) (hsym : ∀ v w, B v w = B w v) (hB : ∀ v, 0 ≤ B v v)
    (hpos : ∀ v, B v v = 0 → v = 0) :
    X ⊆ interior (UniqueBest B X) := by
  intro x hx
  let z : X := ⟨x,hx⟩
  have hself (w : X) (hw : Best B X x w) : w = z := by
    have h : B (w.val-x) (w.val-x) ≤ 0 := by simpa using hw x hx
    exact Subtype.ext (sub_eq_zero.mp (hpos _ (le_antisymm h (hB _))))
  obtain ⟨f,g,hg,hgf,hf,hc',hi⟩ := hc z
  obtain ⟨A,ha,hainj⟩ := normal_inj B hpos f (g z) hc' hi
  rw [hgf.self_of_nhds] at ha
  let U := {p : X × E | f (g p.1) = p.1.val ∧ (g p.1,p.2) ∈ A ∧
    DifferentiableAt ℝ f (g p.1) ∧ ∀ᶠ u in 𝓝 (g p.1), f u ∈ X}
  have hu : U ∈ 𝓝 (z,x) := by
    have tg : Tendsto (fun p : X × E => g p.1) (𝓝 (z,x)) (𝓝 (g z)) :=
      hg.tendsto.comp continuous_fst.continuousAt
    have tg' := tg.prodMk_nhds (continuous_snd.continuousAt (x := (z,x)))
    filter_upwards [continuous_fst.continuousAt.eventually hgf,tg' ha,
      tg.eventually (hc'.eventually (by norm_num)),tg.eventually hf.eventually_nhds]
      with p hp hq hd hv
    exact ⟨hp,hq,hd.differentiableAt (by norm_num),hv⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [near_best hX B z x hself isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)]
    with y hy
  have hh (w : X) (hw : Best B X y w) :
      (g w,y) ∈ A ∧ f (g w) = w.val ∧ normal B f (g w,y) = (0,y) := by
    obtain ⟨he,hA,hd,hv⟩ := (interior_subset (hy w hw) : (w,y) ∈ U)
    refine ⟨hA,he,critical B hsym f _ y hd ?_⟩
    filter_upwards [hv] with t ht
    change B (f (g w) - y) (f (g w) - y) ≤ _
    rw [he]
    exact hw (f t) ht
  intro a b ha hb
  obtain ⟨ha',hfa,hna⟩ := hh a ha
  obtain ⟨hb',hfb,hnb⟩ := hh b hb
  have he : g a = g b := congrArg Prod.fst (hainj ha' hb' (hna.trans hnb.symm))
  exact Subtype.ext (hfa.symm.trans ((congrArg f he).trans hfb))

lemma continuous_best (hX : IsCompact X) (B : Form E)
    (g : E → X) (hg : ∀ y, Best B X y (g y)) :
    ContinuousOn g (UniqueBest B X) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply tendsto_nhds.mpr
  intro W ho hW
  have e := near_best hX B (g y) y (fun w hw => hy w (g y) hw (hg y))
    (ho.prod isOpen_univ) (show (g y,y) ∈ W ×ˢ (univ : Set E) from ⟨hW,mem_univ _⟩)
  exact e.mono fun z hz => (hz (g z) (hg z)).1

theorem retract [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TietzeExtension.{0,0} E]
    (hX : IsCompact X) (hne : X.Nonempty) (hc : Patches F X)
    (B : Form E) (hsym : ∀ v w, B v w = B w v) (hB : ∀ v, 0 ≤ B v v)
    (hpos : ∀ v, B v v = 0 → v = 0) :
    ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ ∃ R : C(E,E),
      (∀ x ∈ X, R x = x) ∧ (∀ y ∈ U, R y ∈ X) ∧
      ∀ y ∈ U, ∀ x : X, Best B X y x → x.val = R y := by
  have ha := unique_near hX hc B hsym hB hpos
  obtain ⟨U,ho,hu,hcl⟩ := normal_exists_closure_subset hX.isClosed isOpen_interior ha
  have hj := hcl.trans interior_subset
  have hex (y : E) : ∃ x : X, Best B X y x := by
    obtain ⟨x,hx,hm⟩ := hX.exists_isMinOn hne
      (f := fun x => B (x-y) (x-y)) (by fun_prop)
    exact ⟨⟨x,hx⟩,fun v hv => hm hv⟩
  choose g hg using hex
  let r : C(↥(closure U),E) :=
    ⟨fun y => (g y.val).val,continuous_subtype_val.comp ((continuous_best hX B g hg).mono hj).domRestrict⟩
  obtain ⟨R,hR⟩ := ContinuousMap.exists_restrict_eq (Y := E) (X := E) (s := closure U) isClosed_closure r
  have hr (y) (hy : y ∈ U) : R y = (g y).val :=
    congrArg (fun f => f (⟨y,subset_closure hy⟩ : ↥(closure U))) hR
  have he (y) (hy : y ∈ U) (x : X) (hx : Best B X y x) : x.val = R y := by
    rw [hr y hy,hj (subset_closure hy) x (g y) hx (hg y)]
  refine ⟨U,ho,hu,R,fun x hx => (he x (hu hx) ⟨x,hx⟩ (best_self B hB _)).symm,
    fun y hy => ?_,he⟩
  rw [hr y hy]
  exact (g y).property

end
end NormalSelection


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-501336.lean#L66-L424 (via LTS Wiki)
-- Credit: @shubhamphal. Only the last result is exposed here.
section

namespace Mathoverflow501336

open Filter Metric Set Topology Complex
open scoped Interval

/-- Coordinate space `ℂⁿ = Fin n → ℂ` with its `ℓ^∞` product norm (whose balls are polydisks). -/
abbrev CSpace (n : ℕ) : Type := Fin n → ℂ

section ParametricCauchy

/-- Cauchy's derivative estimate for a complex-differentiable map on a ball in `ℂⁿ`. -/
private lemma norm_fderiv_le_of_ball_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {φ : CSpace n → E} {x₀ x : CSpace n} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hx : x ∈ ball x₀ (δ / 2))
    (hdiff : DifferentiableOn ℂ φ (ball x₀ δ))
    (hbnd : ∀ y ∈ ball x₀ δ, ‖φ y‖ ≤ M) :
    ‖fderiv ℂ φ x‖ ≤ 4 * M / δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let u : CSpace n := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hvpos)]
  let γ : ℂ → CSpace n := fun w => x + w • u
  have hγ_maps : MapsTo γ (ball 0 (δ / 2)) (ball x₀ δ) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [mem_ball_zero_iff] at hw
    calc ‖x + w • u - x₀‖ = ‖(x - x₀) + w • u‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖w • u‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖w‖ := by rw [norm_smul, hu, mul_one]
      _ < δ / 2 + δ / 2 := add_lt_add hx hw
      _ = δ := add_halves δ
  have hγ_diff : Differentiable ℂ γ := fun _ =>
    (differentiableAt_id.smul_const u).const_add x
  have hcomp_diff : DifferentiableOn ℂ (φ ∘ γ) (ball 0 (δ / 2)) :=
    hdiff.comp hγ_diff.differentiableOn hγ_maps
  have hsub : closedBall (0 : ℂ) (δ / 4) ⊆ ball 0 (δ / 2) :=
    closedBall_subset_ball (by linarith)
  have hderiv_le : ‖deriv (φ ∘ γ) 0‖ ≤ M / (δ / 4) := by
    have hdcl : DiffContOnCl ℂ (φ ∘ γ) (ball 0 (δ / 4)) :=
      (hcomp_diff.mono (by
        rw [closure_ball 0 (by positivity : δ / 4 ≠ 0)]
        exact hsub)).diffContOnCl
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hdcl ?_
    intro w hw
    exact hbnd (γ w) (hγ_maps (hsub (sphere_subset_closedBall hw)))
  have hx_in : x ∈ ball x₀ δ := ball_subset_ball (by linarith) hx
  have hφx : DifferentiableAt ℂ φ x := hdiff.differentiableAt (isOpen_ball.mem_nhds hx_in)
  have hγ0 : HasDerivAt γ u 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
  have hφγ0 : HasFDerivAt φ (fderiv ℂ φ x) (γ 0) := by
    have h0 : γ 0 = x := by simp [γ]
    rw [h0]; exact hφx.hasFDerivAt
  have hchain : HasDerivAt (φ ∘ γ) (fderiv ℂ φ x u) 0 :=
    hφγ0.comp_hasDerivAt (0 : ℂ) hγ0
  have hfu : ‖fderiv ℂ φ x u‖ ≤ 4 * M / δ := by
    rw [← hchain.deriv]
    refine hderiv_le.trans_eq ?_
    ring
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hvpos))]
  calc ‖fderiv ℂ φ x v‖ = ‖(‖v‖ : ℂ) • fderiv ℂ φ x u‖ := by
        conv_lhs => rw [hv_eq, map_smul]
    _ = ‖v‖ * ‖fderiv ℂ φ x u‖ := by simp [norm_smul]
    _ ≤ 4 * M / δ * ‖v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hfu hvpos.le

/-- Any continuous linear map on `ℂⁿ` expands in the standard basis `Pi.single j 1`. -/
private lemma clm_eq_sum_single {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (L : CSpace n →L[ℂ] E) :
    L = ∑ j : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
      (L (Pi.single j 1)) := by
  ext v
  have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : CSpace n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [ContinuousLinearMap.smulRight_apply]

/-- Strong measurability of a parametric Fréchet derivative from continuity in the integration
variable and differentiability in the parameter. -/
private lemma aestronglyMeasurable_fderiv_param {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : CSpace n → ℝ → E} {t₀ : CSpace n} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ∀ t ∈ ball t₀ δ, Continuous (G t))
    (hdiff : ∀ θ : ℝ, DifferentiableAt ℂ (fun t => G t θ) t₀)
    (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun θ => fderiv ℂ (fun t => G t θ) t₀) μ := by
  have heq : (fun θ => fderiv ℂ (fun t => G t θ) t₀) =
      fun θ => ∑ j : Fin n,
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
          (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1)) := by
    funext θ
    exact clm_eq_sum_single _
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
  let smulMap : E →L[ℝ] (CSpace n →L[ℂ] E) :=
    { toFun := fun e =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight e
      map_add' := fun e₁ e₂ => by ext v; simp [smul_add]
      map_smul' := fun r e => by
        ext v
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          RingHom.id_apply, smul_apply]
        exact smul_comm _ _ _
      cont := continuous_clm_apply.mpr fun v => continuous_const.smul continuous_id }
  refine smulMap.continuous.comp_aestronglyMeasurable ?_
  let seq : ℕ → ℝ → E := fun k θ =>
    let h : ℂ := ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)
    h⁻¹ • (G (t₀ + h • Pi.single j 1) θ - G t₀ θ)
  have hseq_meas : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (seq k) μ := by
    intro k
    dsimp only [seq]
    set h : ℂ := ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)
    have hnorm : ‖h‖ < δ := by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity)]
      rw [norm_div, Complex.norm_of_nonneg (by positivity), h1]
      calc δ / 2 / ((k : ℝ) + 1) ≤ δ / 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hk
        _ < δ := by linarith
    have ht_in : t₀ + h • (Pi.single j (1 : ℂ) : CSpace n) ∈ ball t₀ δ := by
      rw [mem_ball, dist_self_add_left, norm_smul]
      have hps : ‖(Pi.single j (1 : ℂ) : CSpace n)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hij : i = j <;> simp [hij]
      calc ‖h‖ * ‖(Pi.single j (1 : ℂ) : CSpace n)‖ ≤ ‖h‖ * 1 :=
            mul_le_mul_of_nonneg_left hps (norm_nonneg h)
        _ < δ := by simpa using hnorm
    exact (((hcont _ ht_in).sub (hcont t₀ (mem_ball_self hδ))).const_smul _).aestronglyMeasurable
  have hseq_lim : ∀ θ : ℝ,
      Tendsto (fun k => seq k θ) atTop (𝓝 (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1))) := by
    intro θ
    have hd : HasDerivAt (fun w : ℂ => G (t₀ + w • Pi.single j 1) θ)
        (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => t₀ + w • (Pi.single j 1 : CSpace n))
          (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j 1 : CSpace n)).const_add t₀
      have hG0 : HasFDerivAt (fun t => G t θ) (fderiv ℂ (fun t => G t θ) t₀)
          (t₀ + (0 : ℂ) • Pi.single j 1) := by
        rw [zero_smul, add_zero]; exact (hdiff θ).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℂ) hG0 h1
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hc_tend : Tendsto (fun k : ℕ => ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)) atTop
        (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => (δ / 2) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        simpa [Function.comp_def] using h1
      · refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) ?_
        exact_mod_cast Nat.succ_ne_zero k
    simpa [seq, Function.comp_def, slope_def_module] using hd.comp hc_tend
  exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hseq_lim)

/-- Complex differentiability under a one-variable circle integral with parameter in `ℂⁿ`. -/
private lemma differentiableOn_circleIntegral_param {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    {F : CSpace n → ℂ → E}
    (hcont : ∀ t ∈ U, ContinuousOn (F t) (sphere c R))
    (hdiff : ∀ ζ ∈ sphere c R, DifferentiableOn ℂ (fun t => F t ζ) U)
    (hbnd : ∀ t₀ ∈ U, ∃ δ > 0, ∃ M : ℝ, ball t₀ δ ⊆ U ∧
      ∀ t ∈ ball t₀ δ, ∀ ζ ∈ sphere c R, ‖F t ζ‖ ≤ M) :
    DifferentiableOn ℂ (fun t => ∮ ζ in C(c, R), F t ζ) U := by
  intro t₀ ht₀
  obtain ⟨δ, hδ, M, hδU, hM⟩ := hbnd t₀ ht₀
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let G : CSpace n → ℝ → E := fun t θ => deriv (circleMap c R) θ • F t (circleMap c R θ)
  let G' : CSpace n → ℝ → CSpace n →L[ℂ] E :=
    fun t θ => deriv (circleMap c R) θ • fderiv ℂ (fun s => F s (circleMap c R θ)) t
  have hcm_mem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => circleMap_mem_sphere c hR.le θ
  have hG_cont : ∀ t ∈ ball t₀ δ, Continuous (G t) := by
    intro t ht
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
      simp only [deriv_circleMap]
      fun_prop
    have h2 : Continuous (fun θ : ℝ => F t (circleMap c R θ)) :=
      (hcont t (hδU ht)).comp_continuous (continuous_circleMap c R) hcm_mem
    exact h1.smul h2
  have hG_diff : ∀ θ : ℝ, ∀ t ∈ ball t₀ (δ / 2), HasFDerivAt (fun s => G s θ) (G' t θ) t := by
    intro θ t ht
    have htU : t ∈ U := hδU (ball_subset_ball (by linarith) ht)
    exact ((hdiff _ (hcm_mem θ)).differentiableAt (hU.mem_nhds htU)).hasFDerivAt.const_smul _
  have hG'_bnd : ∀ θ : ℝ, ∀ t ∈ ball t₀ (δ / 2), ‖G' t θ‖ ≤ R * (4 * M₀ / δ) := by
    intro θ t ht
    have hfd : ‖fderiv ℂ (fun s => F s (circleMap c R θ)) t‖ ≤ 4 * M₀ / δ :=
      norm_fderiv_le_of_ball_bound hδ hM₀ ht
        ((hdiff _ (hcm_mem θ)).mono hδU)
        (fun y hy => (hM y hy _ (hcm_mem θ)).trans (le_max_left M 0))
    have hdcm : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR]
    dsimp only [G']
    rw [norm_smul, hdcm]
    exact mul_le_mul_of_nonneg_left hfd hR.le
  have hs : ball t₀ (δ / 2) ∈ 𝓝 t₀ := ball_mem_nhds t₀ (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, MeasureTheory.AEStronglyMeasurable (G t)
      (MeasureTheory.volume.restrict (Ι 0 (2 * Real.pi))) := by
    filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    exact (hG_cont t ht).aestronglyMeasurable
  have hF_int : IntervalIntegrable (G t₀) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hG_cont t₀ (mem_ball_self hδ)).intervalIntegrable _ _
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' t₀)
      (MeasureTheory.volume.restrict (Ι 0 (2 * Real.pi))) := by
    have h0 : G' t₀ = fun θ => fderiv ℂ (fun s => G s θ) t₀ := funext fun θ =>
      (hG_diff θ t₀ (mem_ball_self (by linarith))).fderiv.symm
    rw [h0]
    exact aestronglyMeasurable_fderiv_param hδ hG_cont
      (fun θ => (hG_diff θ t₀ (mem_ball_self (by linarith))).differentiableAt) _
  have hres := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ : ℝ => R * (4 * M₀ / δ)) hs hF_meas hF_int hF'_meas
    (Eventually.of_forall fun θ _ => hG'_bnd θ) intervalIntegrable_const
    (Eventually.of_forall fun θ _ => hG_diff θ)
  exact hres.differentiableAt.differentiableWithinAt

/-- The Fréchet derivative of a holomorphic map on an open subset of `ℂⁿ` is holomorphic. -/
private lemma differentiableOn_fderiv_of_holomorphic {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {φ : CSpace n → E}
    (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fderiv ℂ φ) U := by
  have heq : fderiv ℂ φ = fun t => ∑ j : Fin n,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
        (fderiv ℂ φ t (Pi.single j 1)) := by
    funext t; exact clm_eq_sum_single _
  rw [heq]
  refine DifferentiableOn.fun_sum fun j _ => ?_
  let smulCLM : E →L[ℂ] (CSpace n →L[ℂ] E) :=
    { toFun := fun e =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight e
      map_add' := fun e₁ e₂ => by ext v; simp [smul_add]
      map_smul' := fun c e => by
        ext v
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          RingHom.id_apply, smul_apply]
        exact smul_comm _ _ _
      cont := continuous_clm_apply.mpr fun v => continuous_const.smul continuous_id }
  intro t₀ ht₀
  have hcont0 : ContinuousAt φ t₀ := (hφ.differentiableAt (hU.mem_nhds ht₀)).continuousAt
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  obtain ⟨δ₂, hδ₂, hbnd₂⟩ := Metric.continuousAt_iff.mp hcont0 1 zero_lt_one
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have h2δ_U : ball t₀ (2 * δ) ⊆ U :=
    (ball_subset_ball (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])).trans hsub₁
  have h2δ_bnd : ∀ y ∈ ball t₀ (2 * δ), ‖φ y‖ ≤ ‖φ t₀‖ + 1 := by
    intro y hy
    have hy2 : dist y t₀ < δ₂ :=
      lt_of_lt_of_le hy (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])
    have hlt : ‖φ y - φ t₀‖ < 1 := by simpa [dist_eq_norm] using hbnd₂ hy2
    calc ‖φ y‖ = ‖(φ y - φ t₀) + φ t₀‖ := by congr 1; abel
      _ ≤ ‖φ y - φ t₀‖ + ‖φ t₀‖ := norm_add_le _ _
      _ ≤ ‖φ t₀‖ + 1 := by linarith
  let ej : CSpace n := Pi.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hij : i = j <;> simp [ej, hij]
  have hshift : ∀ t ∈ ball t₀ δ, ∀ w ∈ ball (0 : ℂ) δ, t + w • ej ∈ ball t₀ (2 * δ) := by
    intro t ht w hw
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [mem_ball_zero_iff] at hw
    calc ‖t + w • ej - t₀‖ = ‖(t - t₀) + w • ej‖ := by congr 1; abel
      _ ≤ ‖t - t₀‖ + ‖w‖ * ‖ej‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖t - t₀‖ + ‖w‖ * 1 := by gcongr
      _ < δ + δ := by linarith
      _ = 2 * δ := by ring
  let r : ℝ := δ / 2
  have hr : 0 < r := by positivity
  have hr_lt : r < δ := half_lt_self hδ
  let H : CSpace n → E := fun t =>
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (1 / w ^ 2) • φ (t + w • ej)
  have hH_diff : DifferentiableOn ℂ H (ball t₀ δ) := by
    refine DifferentiableOn.const_smul ?_ _
    refine differentiableOn_circleIntegral_param isOpen_ball hr ?_ ?_ ?_
    · intro t ht w hw
      have hw0 : w ≠ 0 := by
        intro h; have := mem_sphere_zero_iff_norm.mp hw; rw [h, norm_zero] at this; linarith
      have h1 : ContinuousAt (fun z : ℂ => (1 / z ^ 2 : ℂ)) w :=
        continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hw0)
      have h2 : ContinuousAt (fun z : ℂ => φ (t + z • ej)) w := by
        have hwδ : w ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hr_lt
        have hmem : t + w • ej ∈ U := h2δ_U (hshift t ht w hwδ)
        have hlin : ContinuousAt (fun z : ℂ => t + z • ej) w :=
          (continuousAt_id.smul_const ej).const_add t
        exact ContinuousAt.comp (hφ.differentiableAt (hU.mem_nhds hmem)).continuousAt hlin
      exact (h1.smul h2).continuousWithinAt
    · intro w hw t ht
      have hwδ : w ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hr_lt
      have hmem : t + w • ej ∈ U := h2δ_U (hshift t ht w hwδ)
      exact ((hφ.differentiableAt (hU.mem_nhds hmem)).comp t
        (differentiableAt_id.add_const _)).const_smul _ |>.differentiableWithinAt
    · intro t₁ ht₁
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_ball t₁ ht₁
      refine ⟨ε, hε, (1 / r ^ 2) * (‖φ t₀‖ + 1), hεsub, fun t ht w hw => ?_⟩
      have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hwδ : w ∈ ball (0 : ℂ) δ := by rw [mem_ball_zero_iff, hwn]; exact hr_lt
      rw [norm_smul, one_div, norm_inv, norm_pow, hwn, ← one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact h2δ_bnd _ (hshift t (hεsub ht) w hwδ)
  have hH_eq : EqOn H (fun t => fderiv ℂ φ t ej) (ball t₀ δ) := by
    intro t ht
    have hg_diff : ∀ w ∈ ball (0 : ℂ) δ,
        DifferentiableAt ℂ (fun z : ℂ => φ (t + z • ej)) w := fun w hw =>
      (hφ.differentiableAt (hU.mem_nhds (h2δ_U (hshift t ht w hw)))).comp w
        ((differentiableAt_id.smul_const ej).const_add t)
    have hcauchy := Complex.differentiable_on_off_countable_deriv_eq_smul_circleIntegral
      (s := ∅) hr countable_empty
      (fun w hw => (hg_diff w (closedBall_subset_ball hr_lt hw)).continuousAt.continuousWithinAt)
      (fun w hw => hg_diff w (ball_subset_ball hr_lt.le hw.1))
    simp only [sub_zero] at hcauchy
    have hder : deriv (fun z : ℂ => φ (t + z • ej)) 0 = fderiv ℂ φ t ej := by
      have h1 : HasDerivAt (fun z : ℂ => t + z • ej) ej 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ej).const_add t
      have htU : t ∈ U := h2δ_U (ball_subset_ball (by linarith) ht)
      have h2 : HasFDerivAt φ (fderiv ℂ φ t) (t + (0 : ℂ) • ej) := by
        rw [zero_smul, add_zero]; exact (hφ.differentiableAt (hU.mem_nhds htU)).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℂ) h2 h1).deriv
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    dsimp only [H]
    rw [hcauchy, hder, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hdat : DifferentiableAt ℂ (fun t => fderiv ℂ φ t ej) t₀ :=
    ((hH_diff.differentiableAt (ball_mem_nhds t₀ hδ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ball_mem_nhds t₀ hδ) hH_eq.symm))
  exact (smulCLM.differentiableAt.comp t₀ hdat).differentiableWithinAt

private lemma holomorphic_contDiffOn_nat.{u} {n : ℕ} {U : Set (CSpace n)} (hU : IsOpen U) :
    ∀ (m : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {φ : CSpace n → E}, DifferentiableOn ℂ φ U → ContDiffOn ℂ m φ U
  | 0, _, _, _, _, _, hφ => contDiffOn_zero.mpr hφ.continuousOn
  | m + 1, _, _, _, _, _, hφ => by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hφ, by simp,
      holomorphic_contDiffOn_nat hU m (differentiableOn_fderiv_of_holomorphic hU hφ)⟩

/-- Every complex-differentiable map on an open subset of `ℂⁿ` into a complete complex normed
space is `C^∞` over `ℂ`. -/
lemma holomorphic_contDiffOn {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {φ : CSpace n → E} (hφ : DifferentiableOn ℂ φ U) :
    ContDiffOn ℂ (⊤ : ℕ∞) φ U :=
  contDiffOn_infty.mpr fun m => holomorphic_contDiffOn_nat hU m hφ

end ParametricCauchy

end Mathoverflow501336
end


namespace NormalSelection
open OMA.S_wp_hodge_conjecture HodgeSupport PolynomialDescent
open Set Filter Topology
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

lemma hol_patch {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (hg : HolLiftInto X U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 2 (fun t => projPt (g t)) u := by
  have hc := (Mathoverflow501336.holomorphic_contDiffOn hg.1 hg.2.1).contDiffAt
    (hg.1.mem_nhds hu)
  have hc' : ContDiffAt ℝ 2 g u := (hc.restrict_scalars ℝ).of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have h (i j) : ContDiffAt ℝ 2 (fun t => g t i * star (g t j)) u :=
    (contDiffAt_pi.mp hc' i).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp u (contDiffAt_pi.mp hc' j))
  have hs : ContDiffAt ℝ 2 (fun t => ∑ j, g t j * star (g t j)) u :=
    ContDiffAt.sum (fun i _ => h i i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact (h ij.1 ij.2).mul (hs.inv (sum_mul_star_ne_zero (hg.2.2 u hu).1))

theorem patches (hX : SmoothProj n d X) : Patches (HChartSpace d) X := by
  intro x
  obtain ⟨U,V,g,h,hg,hV,hx,he,hc,hl,hi⟩ := hX.2.2 _ x.property
  have mem (z) (hz : z ∈ X ∩ V) : h z ∈ U ∧ projPt (g (h z)) = z := by
    rw [← he] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    dsimp
    rw [hl u hu]
    exact ⟨hu,rfl⟩
  have hm := (mem _ ⟨x.property,hx⟩).1
  have hv : ∀ᶠ w : X in 𝓝 x, w.val ∈ X ∩ V := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)]
      with w hw
    exact ⟨w.property,hw⟩
  refine ⟨fun u => projPt (g u),fun w => h w.val,?_,hv.mono fun w hw => (mem _ hw).2,
    ?_, hol_patch hg hm,hi _ hm⟩
  · exact (hc x.val ⟨x.property,hx⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,hv⟩)
  · filter_upwards [hg.1.mem_nhds hm] with t ht
    exact (hg.2.2 t ht).2

end
end NormalSelection


namespace TubeRank
open Set MvPolynomial PolynomialSelection
noncomputable section
variable {σ τ A : Type} [CommRing A] [Algebra ℂ A]

lemma rank_bound [IsDomain A] [Fintype σ] [Fintype τ] (x : σ → A) (y : τ → A)
    (hy : AlgebraicIndependent ℂ y)
    (hi : ∀ j, (aeval (R := ℂ) x).toRingHom.IsIntegralElem (y j)) :
    Fintype.card τ ≤ Fintype.card σ := by
  have hs : range y ⊆ (AlgebraicIndependent.matroid ℂ A).closure (range x) := by
    rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
    rintro _ ⟨j,rfl⟩
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    apply IsIntegral.isAlgebraic
    exact RingHom.IsIntegralElem.of_comp (f := (aeval (R := ℂ) x).rangeRestrict.toRingHom)
      (g := (aeval (R := ℂ) x).range.val.toRingHom) (hi j)
  have h := (AlgebraicIndependent.matroid_indep_iff.mpr hy.to_subtype_range).encard_le_eRk_of_subset hs
  rw [Matroid.eRk_closure_eq] at h
  have h' := h.trans (Matroid.eRk_le_encard _ _)
  rw [← image_univ,← image_univ,hy.injective.encard_image] at h'
  simpa only [encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le] using
    h'.trans (encard_image_le x univ)

/-- Pass to a prime quotient disjoint from nonzero polynomials in the putatively
independent outputs. This permits the input ring to have zero divisors. -/
lemma dependence [Fintype σ] [Fintype τ] (x : σ → A) (y : τ → A)
    (hlt : Fintype.card σ < Fintype.card τ)
    (hi : ∀ j, (aeval (R := ℂ) x).toRingHom.IsIntegralElem (y j)) :
    ∃ p : MvPolynomial τ ℂ, p ≠ 0 ∧ aeval (R := ℂ) y p = 0 := by
  by_contra! hn
  let S := (nonZeroDivisors (MvPolynomial τ ℂ)).map (aeval (R := ℂ) y).toMonoidHom
  have hd : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨p,hp,rfl⟩
    exact hn p (mem_nonZeroDivisors_iff_ne_zero.mp hp) hx
  obtain ⟨P,hP,_,hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
  let π : A →ₐ[ℂ] (A ⧸ P) := Ideal.Quotient.mkₐ ℂ P
  have h : AlgebraicIndependent ℂ (fun j => π (y j)) := by
    unfold AlgebraicIndependent
    rw [← comp_aeval]
    intro a b he
    by_contra hne
    have hm : aeval (R := ℂ) y (a-b) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (π.comp (aeval (R := ℂ) y)) (a-b) = 0
      rw [map_sub, he, sub_self]
    exact Set.disjoint_left.mp hPS hm
      ⟨a-b, mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hne), rfl⟩
  apply hlt.not_ge
  apply rank_bound (fun i => π (x i)) _ h
  intro j
  rw [← comp_aeval]
  exact (hi j).map π.toRingHom

/-- Removing the time factor allows specialization even when all stationary
systems degenerate at time zero. -/
lemma specialize {ι : Type} (t : ι → ℂ) (z : ι → τ → ℂ) (ht : ∀ i, t i ≠ 0)
    (P : MvPolynomial (Option τ) ℂ) (hp : P ≠ 0)
    (he : ∀ i, eval (fun j => j.elim (t i) (z i)) P = 0) :
    ∃ p : MvPolynomial τ ℂ, p ≠ 0 ∧
    ∀ v, (0,v) ∈ closure (range (fun i => (t i,z i))) → eval v p = 0 := by
  let F := optionEquivLeft ℂ τ P
  have hf : F ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℂ τ).injective).mpr hp
  obtain ⟨Q,hQ,hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hf 0
  simp only [map_zero,sub_zero,Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hQ hq
  refine ⟨Q.eval 0,hq,?_⟩
  let g (w : ℂ × (τ → ℂ)) := (Q.map (eval w.2)).eval w.1
  have hc : Continuous g := by
    unfold g
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ fun i _ => ((continuous_eval _).comp continuous_snd).mul (continuous_fst.pow _)
  have hz : closure (range (fun i => (t i,z i))) ⊆ {w | g w = 0} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    rintro _ ⟨i,rfl⟩
    have h := he i
    rw [optionEquivLeft_elim_eval,show optionEquivLeft ℂ τ P = F from rfl,hQ,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ht i))
  intro v hv
  have h : (Q.map (eval v)).eval 0 = 0 := hz hv
  simpa only [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map] using h

end
end TubeRank


namespace TubeRank
open Set MvPolynomial PolynomialSelection
noncomputable section

variable {σ τ ι κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]

omit [Fintype σ] in
lemma eval_pi (u : σ → ι → ℂ) (i : ι) (p : MvPolynomial σ ℂ) :
    aeval u p i = eval (fun j => u j i) p := by
  let e : (ι → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : ι => ℂ) i
  change (e.comp (aeval u)) p = _
  rw [comp_aeval,aeval_eq_eval]
  rfl

/-- Linear combinations of scaled solutions are integral over the parameter
ring, even if the coordinates of different solutions are unrelated. -/
lemma family {d : ℕ} (p : σ → MvPolynomial σ (MvPolynomial κ ℂ))
    (hp : ∀ i, (p i).totalDegree ≤ d) (c : MvPolynomial κ ℂ)
    (u : κ → ι → ℂ) (x : σ → ι → ℂ)
    (hx : ∀ i j, eval (fun k => u k i) c * (x j i)^(d+1) =
      eval₂Hom (eval (fun k => u k i)) (fun j => x j i) (p j))
    (a : τ → MvPolynomial κ ℂ) (b : τ → σ → MvPolynomial κ ℂ)
    (y : τ → ι → ℂ)
    (hy : ∀ j i, y j i = eval (fun k => u k i) (a j) +
      ∑ l, eval (fun k => u k i) (b j l) * (eval (fun k => u k i) c * x l i))
    (hlt : Fintype.card κ < Fintype.card τ) :
    ∃ P : MvPolynomial τ ℂ, P ≠ 0 ∧ ∀ i, eval (fun j => y j i) P = 0 := by
  let R := MvPolynomial κ ℂ
  let ρ := (aeval (R := ℂ) u).toRingHom
  let : Algebra R (ι → ℂ) := ρ.toAlgebra
  have hr (q : R) (i : ι) : algebraMap R (ι → ℂ) q i = eval (fun k => u k i) q :=
    eval_pi u i q
  have h (j) : algebraMap R (ι → ℂ) c * x j ^ (d+1) = aeval x (p j) := by
    funext i
    rw [Pi.mul_apply,Pi.pow_apply,hr,hx,aeval_eq_eval₂Hom]
    let e := Pi.evalRingHom (fun _ : ι => ℂ) i
    change _ = e (eval₂Hom (algebraMap R (ι → ℂ)) x (p j))
    rw [← RingHom.comp_apply,comp_eval₂Hom]
    exact eval₂Hom_congr (RingHom.ext fun q => (hr q i).symm) rfl rfl
  have hi (j : τ) : IsIntegral R (y j) := by
    have he : y j = algebraMap R (ι → ℂ) (a j) + ∑ l,
        algebraMap R (ι → ℂ) (b j l) * (algebraMap R (ι → ℂ) c * x l) := by
      funext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply,hr]
      exact hy j i
    rw [he]
    exact isIntegral_algebraMap.add (IsIntegral.sum _ fun l _ =>
      isIntegral_algebraMap.mul (scaled_integral c p hp x h l))
  obtain ⟨P,hP,hp'⟩ := dependence u y hlt hi
  refine ⟨P,hP,fun i => ?_⟩
  rw [← eval_pi,hp',Pi.zero_apply]

abbrev RealBase (τ : Type) := MvPolynomial τ ℝ
abbrev Poly (σ τ : Type) := MvPolynomial σ (RealBase τ)
abbrev Base (τ : Type) := MvPolynomial (Option τ) ℂ

def extend (τ : Type) : RealBase τ →+* Base τ :=
  (rename (some : τ → Option τ) (R := ℂ)).toRingHom.comp (MvPolynomial.map Complex.ofRealHom)

def parms (z : ℂ) (v : τ → ℝ) (j : Option τ) : ℂ :=
  j.elim z fun i => (v i : ℂ)

omit [Fintype τ] in
lemma eval_extend (z : ℂ) (v : τ → ℝ) :
    (eval (parms z v)).comp (extend τ) = Complex.ofRealHom.comp (eval v) := by
  apply RingHom.ext
  intro q
  induction q using MvPolynomial.induction_on with
  | C c => simp [extend]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,hf];simp [extend,parms]

omit [Fintype σ] [Fintype τ] in
lemma eval_extended (p : Poly σ τ) (z : ℂ) (v : τ → ℝ) (x : σ → ℝ) :
    eval₂Hom (eval (parms z v)) (fun i => (x i : ℂ)) (MvPolynomial.map (extend τ) p) =
      (eval₂Hom (eval v) x p : ℂ) := by
  change eval₂ _ _ _ = (Complex.ofRealHom.comp (eval₂Hom (eval v) x)) p
  rw [eval₂_map,comp_eval₂Hom,eval_extend]
  rfl

/-- A family of real solutions x in parameters v, with diagonal leading powers
and arbitrary nonzero leading coefficient. Allow an extra complex scalar and
an arbitrary linear readout, without increasing projective dimension. -/
lemma cone_relation {r D : ℕ} (v : ι → Option (Fin r) → ℝ) (x : ι → σ → ℝ)
    (ht : ∀ i, v i none ≠ 0) (c : RealBase (Option (Fin r)))
    (hc : ∀ i, eval (v i) c ≠ 0) (p : σ → Poly σ (Option (Fin r)))
    (hp : ∀ j, (MvPolynomial.map (extend _) (p j)).totalDegree ≤ D)
    (hx : ∀ i j, eval (v i) c * (x i j)^(D+1) = eval₂Hom (eval (v i)) (x i) (p j))
    (L : Fin (r+2) → σ → ℂ) :
    ∃ P : MvPolynomial (Fin (r+2)) ℂ, P ≠ 0 ∧
      ∀ w, (0,w) ∈ closure (range (fun i : ι × ℂ =>
        ((v i.1 none : ℂ),fun j => i.2 * ∑ l, L j l * (x i.1 l : ℂ)))) → eval w P = 0 := by
  let u (k) (i : ι × ℂ) := parms (i.2 / (eval (v i.1) c : ℂ)) (v i.1) k
  let t (i : ι × ℂ) := (v i.1 none : ℂ)
  let z (i : ι × ℂ) (j) := i.2 * ∑ l, L j l * (x i.1 l : ℂ)
  let a : Option (Fin (r+2)) → Base (Option (Fin r)) :=
    fun j => j.elim (X (some none)) (fun _ => 0)
  let b : Option (Fin (r+2)) → σ → Base (Option (Fin r)) :=
    fun j l => j.elim 0 (fun k => X none * C (L k l))
  let y (j : Option (Fin (r+2))) (i : ι × ℂ) := j.elim (t i) (z i)
  have hu (i : ι × ℂ) (q : RealBase (Option (Fin r))) :
      eval (fun k => u k i) (extend _ q) = (eval (v i.1) q : ℂ) :=
    DFunLike.congr_fun (eval_extend (i.2 / (eval (v i.1) c : ℂ)) (v i.1)) q
  have he (i : ι × ℂ) (j) :
      eval (fun k => u k i) (extend _ c) * (x i.1 j : ℂ)^(D+1) =
        eval₂Hom (eval (fun k => u k i)) (fun j => (x i.1 j : ℂ)) (MvPolynomial.map (extend _) (p j)) := by
    rw [hu,← Complex.ofReal_pow,← Complex.ofReal_mul,hx]
    exact (eval_extended _ _ _ _).symm
  have hy (j) (i) : y j i = eval (fun k => u k i) (a j) +
      ∑ l, eval (fun k => u k i) (b j l) * (eval (fun k => u k i) (extend _ c) * (x i.1 l : ℂ)) := by
    cases j with
    | none => simp [y,t,a,b,u,parms]
    | some j =>
      simp only [y,z,a,b,Option.elim_some,map_zero,zero_add,map_mul,eval_X,eval_C,hu,Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hn : (eval (v i.1) c : ℂ) ≠ 0 := by exact_mod_cast hc i.1
      change _ = i.2 / (eval (v i.1) c : ℂ) * _ * _
      field_simp
  obtain ⟨P,hP,hpe⟩ := family _ hp (extend _ c) u (fun j i => (x i.1 j : ℂ)) he a b y hy (by simp)
  exact specialize t z (fun i => by unfold t; exact_mod_cast ht i.1) P hP hpe

end
end TubeRank


namespace TubeRank
open Set MvPolynomial PolynomialSelection Filter
noncomputable section
variable {σ : Type} [Fintype σ] {r : ℕ}

def vars (s : Fin r → ℝ) (t : ℝ) (j : Option (Fin r)) := j.elim t s

lemma stationary (P : Poly σ (Option (Fin r))) (s : Fin r → ℝ) (t : ℝ)
    (D : ℕ) (x : σ → ℝ)
    (hm : ∀ u, eval₂Hom (eval (vars s t)) x P + t^2 * radial D x ≤
      eval₂Hom (eval (vars s t)) u P + t^2 * radial D u) (j : σ) :
    eval (vars s t) ((↑(2*D+2 : ℕ) : RealBase (Option (Fin r))) * X none ^ 2) * x j ^ (2*D+1) =
      eval₂Hom (eval (vars s t)) x (- pderiv j P) := by
  classical
  let f (w : ℝ) := eval₂ (eval (vars s t)) (Function.update x j w) P +
    t^2 * radial D (Function.update x j w)
  have h : IsLocalMin f (x j) := by
    apply Eventually.of_forall
    intro w
    unfold f
    rw [Function.update_eq_self]
    exact hm _
  have he : eval₂Hom (eval (vars s t)) x (pderiv j P) +
      t^2 * (↑(2*D+2 : ℕ) * x j ^ (2*D+1)) = 0 :=
    h.hasDerivAt_eq_zero ((hasDerivAt_eval_update P _ x j).add
      ((radial_deriv D x j).const_mul _))
  rw [map_mul,map_pow,eval_X,show vars s t none = t from rfl,map_natCast,map_neg]
  linear_combination he

/-- A single nonzero polynomial controls the full complex cone over a
linear readout of a selected family of constrained minimizers. -/
theorem minimizer_cone (P : Poly σ (Option (Fin r))) (a : (σ → ℝ) → ℝ)
    (q : (Fin r → ℝ) → (σ → ℝ) → ℝ)
    (hP : ∀ s t x, eval₂Hom (eval (vars s t)) x P = a x + t * q s x)
    (ha : Continuous a) (hq : ∀ s, Continuous (q s))
    (han : ∀ x, 0 ≤ a x) (hqn : ∀ s x, 0 ≤ q s x)
    (hk : IsCompact {x | a x ≤ 1}) (hx : ∃ x, a x = 0)
    (L : Fin (r+2) → σ → ℂ) :
    ∃ Q : MvPolynomial (Fin (r+2)) ℂ, Q ≠ 0 ∧
      ∀ s, ∃ z, a z = 0 ∧ (∀ y, a y = 0 → q s z ≤ q s y) ∧
        ∀ b : ℂ, eval (fun j => b * ∑ l, L j l * (z l : ℂ)) Q = 0 := by
  classical
  let p (i : σ) := -pderiv i P
  let d (i : σ) := (MvPolynomial.map (extend _) (p i)).totalDegree
  let D := Finset.univ.sup d
  have hp (i) : d i ≤ 2*D :=
    (show d i ≤ D from Finset.le_sup (f := d) (Finset.mem_univ i)).trans (by omega)
  let A (s) := {w : ℝ × (σ → ℝ) | 0 < w.1 ∧ ∀ y,
    cost a (q s) (radial D) w.1 w.2 ≤ cost a (q s) (radial D) w.1 y}
  let I := {w : (Fin r → ℝ) × ℝ × (σ → ℝ) // w.2 ∈ A w.1}
  let v (i : I) := vars i.val.1 i.val.2.1
  let x (i : I) := i.val.2.2
  let c : RealBase (Option (Fin r)) := (↑(2*D+2 : ℕ) : RealBase (Option (Fin r))) * X none ^ 2
  have ht (i : I) : v i none ≠ 0 := i.property.1.ne'
  have hc (i : I) : eval (v i) c ≠ 0 := by
    unfold c
    rw [map_mul,map_natCast,map_pow,eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (ht i))
  have he (i : I) (j) : eval (v i) c * (x i j)^(2*D+1) = eval₂Hom (eval (v i)) (x i) (p j) := by
    apply stationary P i.val.1 i.val.2.1 D _ _ j
    simp only [hP]
    exact i.property.2
  obtain ⟨Q,hQ,h⟩ := cone_relation v x ht c hc p hp he L
  refine ⟨Q,hQ,?_⟩
  intro s
  obtain ⟨w,hw⟩ := hx
  have hr : Continuous (radial D : (σ → ℝ) → ℝ) := by unfold radial; fun_prop
  obtain ⟨z,hz,hm,hz'⟩ := constrained_limit a (q s) (radial D) ha (hq s) hr han (hqn s)
    (radial_nonneg D) hk w hw
  refine ⟨z,hz,hm,?_⟩
  intro b
  apply h
  let f (u : ℝ × (σ → ℝ)) := ((u.1 : ℂ),fun j => b * ∑ l, L j l * (u.2 l : ℂ))
  have hf : Continuous f := by unfold f; fun_prop
  have hsub : MapsTo f (A s) (range (fun i : I × ℂ =>
      ((v i.1 none : ℂ), fun j => i.2 * ∑ l, L j l * (x i.1 l : ℂ)))) :=
    fun u hu => ⟨(⟨(s,u),hu⟩,b),rfl⟩
  simpa only [f,Complex.ofReal_zero] using hsub.closure hf hz'

end
end TubeRank


namespace NormalSelection
open PolynomialSelection PolynomialDescent OMA.S_wp_hodge_conjecture
open Set MvPolynomial
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

def frame (n : ℕ) := (Module.finBasis ℝ (HSpace n)).equivFun

def axis (i : Axes n) : HSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (frame n).toContinuousLinearEquiv.toContinuousLinearMap

def metric (n : ℕ) : Form (HSpace n) :=
  ∑ i : Axes n, (axis i).smulRight (axis i)

lemma metric_eq (x y : HSpace n) : metric n x y = ∑ i, frame n x i * frame n y i := by
  simp [metric,axis]

lemma metric_sq (x : HSpace n) : metric n x x = sizeSq (frame n x) := by
  simp [metric_eq,sizeSq,sq]

theorem neighborhood (hX : SmoothProj n d X) :
    ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ ∃ R : C(HSpace n,HSpace n),
      (∀ x ∈ X, R x = x) ∧ (∀ y ∈ U, R y ∈ X) ∧
      ∀ y ∈ U, ∀ x : X, Best (metric n) X y x → x.val = R y := by
  apply retract (compact_projective hX.1) hX.2.1.nonempty (patches hX)
  · intro v w
    simp [metric_eq, mul_comm]
  · intro v
    rw [metric_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro v hv
    rw [metric_sq] at hv
    apply (frame n).injective
    rw [map_zero]
    funext i
    have h := coord_sq (frame n v) i
    rw [hv] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

abbrev rep (u : Lift n → ℝ) : HSpace n := chartReal 0 u

lemma frame_rep (u : Lift n → ℝ) : frame n (rep u) = fun i => u (some i) := by
  unfold rep chartReal frame
  rw [zero_add,← Module.Basis.equivFun_symm_apply]
  exact LinearEquiv.apply_symm_apply _ _

lemma linear_readout (u : Lift n → ℝ) (ij : Pair n) :
    rep u ij = ∑ l : Lift n, direction n l ij * (u l : ℂ) := by
  simp [rep,chartReal,Fintype.sum_option,direction,Finset.sum_apply,Complex.real_smul,mul_comm]

/-- One extra coordinate makes the zero set a compact cover of X.
All nearest points can thus be found by polynomial minimization. -/
lemma penalty (hX : ProjAlg n X) :
    ∃ p : RPoly n, (∀ u, 0 ≤ eval u p) ∧ IsCompact {u | eval u p ≤ 1} ∧
      (∀ u, eval u p = 0 → rep u ∈ X) ∧ ∀ x ∈ X, ∃ u, eval u p = 0 ∧ rep u = x := by
  obtain ⟨S,hS⟩ := matrix_equations hX
  obtain ⟨f,hf⟩ := energy_poly 0 S
  have hv : Continuous (fun x => sizeSq (frame n x)) := by
    have h : Continuous (frame n) := (frame n).toLinearMap.continuous_of_finiteDimensional
    unfold sizeSq
    fun_prop
  obtain ⟨B,hB⟩ := (compact_projective hX).exists_bound_of_continuousOn hv.continuousOn
  let M := |B|
  have hm : 0 ≤ M := abs_nonneg _
  let p := f ^ 2 + ((∑ i : Lift n, (MvPolynomial.X i : RPoly n) ^ 2) - C M)^2
  have he (u : Lift n → ℝ) : eval u p = (energy S (rep u))^2 + (sizeSq u - M)^2 := by
    simp [p,hf,rep,sizeSq]
  have hz (u : Lift n → ℝ) : eval u p = 0 ↔ rep u ∈ X ∧ sizeSq u = M := by
    rw [he,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff,sq_eq_zero_iff,hS,sub_eq_zero]
  refine ⟨p,fun u => by rw [he]; positivity,?_,fun u hu => ((hz u).mp hu).1,?_⟩
  · apply (isCompact_Icc (a := fun _ : Lift n => -(M+2)) (b := fun _ => M+2)).of_isClosed_subset
      (isClosed_le (continuous_eval p) continuous_const)
    intro u hu
    change eval u p ≤ 1 at hu
    rw [he] at hu
    have h : sizeSq u ≤ M+1 := by nlinarith only [hu,sq_nonneg (energy S (rep u))]
    constructor <;> intro i <;> dsimp <;> nlinarith only [coord_sq u i,h,hm,sq_nonneg M]
  intro x hx
  have h : sizeSq (frame n x) ≤ M := (le_abs_self _).trans ((hB x hx).trans (le_abs_self _))
  let u : Lift n → ℝ := fun i => i.elim (Real.sqrt (M-sizeSq (frame n x))) (frame n x)
  have hu : sizeSq u = M := by
    rw [sizeSq,Fintype.sum_option]
    change Real.sqrt (M-sizeSq (frame n x)) ^ 2 + sizeSq (frame n x) = M
    rw [Real.sq_sqrt (sub_nonneg.mpr h),sub_add_cancel]
  have he' : rep u = x := (frame n).injective (frame_rep u)
  exact ⟨u,(hz u).mpr ⟨he'.symm ▸ hx,hu⟩,he'⟩

end
end NormalSelection


namespace NormalSelection
open PolynomialSelection PolynomialDescent OMA.S_wp_hodge_conjecture HodgeSubdivision
open Set MvPolynomial
noncomputable section
variable {n r : ℕ} {X U : Set (HSpace n)}

def center (w : Fin (r+1) → HSpace n) (s : Fin r → ℝ) : HSpace n :=
  (1 - ∑ i, s i) • w 0 + ∑ i, s i • w i.succ

lemma center_eq (w : Fin (r+1) → HSpace n) (v : BarySimplex r) :
    center w (fun i => v.val i.succ) = blend w v := by
  change _ = ∑ i, v.val i • w i
  have h := v.property.2
  rw [Fin.sum_univ_succ] at h ⊢
  unfold center
  rw [← h,add_sub_cancel_right]

def distSq (w : Fin (r+1) → HSpace n) (s : Fin r → ℝ) (u : Lift n → ℝ) :=
  metric n (rep u - center w s) (rep u - center w s)

def centerPoly (w : Fin (r+1) → HSpace n) (j : Axes n) : TubeRank.RealBase (Option (Fin r)) :=
  (1 - ∑ i : Fin r, MvPolynomial.X (some i)) * C (frame n (w 0) j) +
    ∑ i, MvPolynomial.X (some i) * C (frame n (w i.succ) j)

lemma eval_center (w : Fin (r+1) → HSpace n) (s : Fin r → ℝ) (t : ℝ) (j : Axes n) :
    eval (TubeRank.vars s t) (centerPoly w j) = frame n (center w s) j := by
  simp [centerPoly,center,TubeRank.vars,Finset.sum_apply]

lemma eval_const (s : Fin r → ℝ) (t : ℝ) (u : Lift n → ℝ) (p : RPoly n) :
    eval₂Hom (eval (TubeRank.vars s t)) u (MvPolynomial.map C p) = eval u p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, eval₂Hom_C,eval_C,eval_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval₂Hom_X',eval_X,hf]

lemma polynomial (w : Fin (r+1) → HSpace n) (p : RPoly n) :
    ∃ P : TubeRank.Poly (Lift n) (Option (Fin r)),
      ∀ s t u, eval₂Hom (eval (TubeRank.vars s t)) u P = eval u p + t * distSq w s u := by
  refine ⟨MvPolynomial.map C p + C (MvPolynomial.X none) *
    ∑ i : Axes n, (MvPolynomial.X (some i) - C (centerPoly w i))^2,?_⟩
  intro s t u
  rw [distSq,metric_sq,map_sub,frame_rep]
  simp only [map_add,map_mul,map_sub,map_pow,map_sum,eval₂Hom_C,eval₂Hom_X',eval_X,
    eval_center,eval_const,sizeSq,Pi.sub_apply]
  rfl

lemma simplex_cone (hX : ProjAlg n X) (hne : X.Nonempty)
    (R : C(HSpace n,HSpace n)) (hR : ∀ y ∈ U, ∀ x : X, Best (metric n) X y x → x.val = R y)
    (w : Fin (r+1) → HSpace n) (e : Fin (r+2) → Fin (n+1)) (j : Fin (n+1)) :
    ∃ Q : MvPolynomial (Fin (r+2)) ℂ, Q ≠ 0 ∧
      ∀ v, blend w v ∈ U → ∀ b : ℂ, eval (fun i => b * R (blend w v) (e i,j)) Q = 0 := by
  obtain ⟨p,hp,hc,hz,hcov⟩ := penalty hX
  obtain ⟨P,hP⟩ := polynomial w p
  have hq (s) : Continuous (distSq w s) := by
    unfold distSq rep chartReal
    fun_prop
  have hn (s u) : 0 ≤ distSq w s u := by
    rw [distSq,metric_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨z,hzx⟩ := hne
  obtain ⟨u,hu,_⟩ := hcov _ hzx
  obtain ⟨Q,hQ,h⟩ := TubeRank.minimizer_cone P (fun v => eval v p) (distSq w) hP
    (continuous_eval _) hq hp hn hc ⟨u,hu⟩ (fun i l => direction n l (e i,j))
  refine ⟨Q,hQ,?_⟩
  intro v hv b
  obtain ⟨a,ha,hm,he⟩ := h (fun i => v.val i.succ)
  have hbest : Best (metric n) X (blend w v) ⟨rep a,hz _ ha⟩ := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := hcov y hy
    simpa only [distSq,center_eq] using hm l hl
  have hval : rep a = R (blend w v) := hR _ hv _ hbest
  simp only [← hval,linear_readout]
  exact he b

end
end NormalSelection


namespace NormalSelection
open OMA.S_wp_hodge_conjecture HodgeSupport HodgeSubdivision
open SingleCocycle CoordinateCriteria Set MvPolynomial
noncomputable section
variable {n r : ℕ} {X U T : Set (HSpace n)}

lemma cone_part {σ : Type} [Nonempty σ] (Q : MvPolynomial σ ℂ) (hq : Q ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : MvPolynomial σ ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      ∀ z : σ → ℂ, (∀ t : ℂ, eval (t • z) Q = 0) → eval z p = 0 := by
  let q := MvPolynomial.X (Classical.arbitrary σ) * Q
  have hn : q ≠ 0 := mul_ne_zero (X_ne_zero _) hq
  obtain ⟨m,hm,h⟩ : ∃ m ∈ Finset.range (q.totalDegree+1), homogeneousComponent m q ≠ 0 := by
    by_contra! hall
    exact hn ((sum_homogeneousComponent q).symm.trans (Finset.sum_eq_zero hall))
  have hpos : 0 < m := by
    by_contra! h'
    apply h
    rw [Nat.eq_zero_of_le_zero h', homogeneousComponent_zero]
    simp [q, ← MvPolynomial.constantCoeff_eq]
  refine ⟨m,hpos,_,homogeneousComponent_isHomogeneous _ _,h,?_⟩
  intro z hz
  let f : Polynomial ℂ := ∑ i ∈ Finset.range (q.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i q))
  have hf : f = 0 := by
    apply Polynomial.funext
    intro t
    have h' : eval (t • z) q = 0 := by rw [show q = _ * Q from rfl,map_mul,hz,mul_zero]
    conv_lhs at h' => rw [← sum_homogeneousComponent q,map_sum]
    rw [Polynomial.eval_zero,← h']
    unfold f
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.eval_monomial,homogeneous_scale (homogeneousComponent_isHomogeneous i q),mul_comm]
  have he := congrArg (fun F : Polynomial ℂ => F.coeff m) hf
  simpa [f,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hm] using he

lemma cone_support (hX : ProjAlg n X) (hs : T ⊆ X)
    (h : ∀ e : Fin (r+2) → Fin (n+1), ∃ Q : MvPolynomial (Fin (r+2)) ℂ, Q ≠ 0 ∧
      ∀ z, z ≠ 0 → projPt z ∈ T → ∀ t : ℂ, eval (t • z ∘ e) Q = 0) :
    ∃ Y ⊆ X, T ⊆ Y ∧ SmallSupport n r Y := by
  classical
  obtain ⟨E,he,hx⟩ := hX
  let G := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ m, p.IsHomogeneous m) ∧
    ∀ z, z ≠ 0 → projPt z ∈ T → eval z p = 0}
  let Y := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ p ∈ E ∪ G, eval z p = 0}
  have hh (p) (h' : p ∈ E ∪ G) : ∃ e, p.IsHomogeneous e := by
    rcases h' with hp|hp
    · exact he p hp
    exact hp.1
  have hy : ProjAlg n Y := ⟨E ∪ G,hh,fun _ => Iff.rfl⟩
  refine ⟨Y,?_,?_,(coordinate_iff hy).mpr ?_⟩
  · rintro x ⟨z,hz,h',hE⟩
    exact (hx x).mpr ⟨z,hz,h',fun p hp => hE p (.inl hp)⟩
  · intro x ht
    obtain ⟨z,hz,heq,hE⟩ := (hx x).mp (hs ht)
    refine ⟨z,hz,heq,?_⟩
    rintro p (hp|hp)
    · exact hE p hp
    exact hp.2 z hz (heq.symm ▸ ht)
  · intro e
    obtain ⟨Q,hQ,hv⟩ := h e
    obtain ⟨m,hm,p,hp,hn,hz⟩ := cone_part Q hQ
    obtain ⟨q,hq,heq⟩ := eval_linear (fun j i => if i = e j then 1 else 0) p hp
    have he' (z) : eval z q = eval (z ∘ e) p := by simpa [Function.comp_def] using heq z
    have hg : q ∈ G := ⟨⟨m,hq⟩,fun z ha ht => (he' z).trans (hz _ (hv z ha ht))⟩
    refine ⟨m,hm,p,hp,hn,fun z ha ht => ?_⟩
    rw [← he']
    exact point_equations hh (X := Y) (fun _ => Iff.rfl) ha ht q (.inr hg)

/-- Only use the portion of each affine simplex that lies in the region
of unique nearest points. -/
lemma simplex_support (hX : ProjAlg n X) (hne : X.Nonempty)
    (R : C(HSpace n,HSpace n)) (hr : ∀ y ∈ U, R y ∈ X)
    (hR : ∀ y ∈ U, ∀ x : X, Best (metric n) X y x → x.val = R y)
    (w : Fin (r+1) → HSpace n) :
    ∃ Y ⊆ X, SmallSupport n r Y ∧ ∀ v, blend w v ∈ U → R (blend w v) ∈ Y := by
  let T := {x | ∃ v, blend w v ∈ U ∧ R (blend w v) = x}
  have hs : T ⊆ X := by rintro _ ⟨v,hv,rfl⟩;exact hr _ hv
  suffices ∃ Y ⊆ X, T ⊆ Y ∧ SmallSupport n r Y by
    obtain ⟨Y,hy,h,ha⟩ := this
    exact ⟨Y,hy,ha,fun v hv => h ⟨v,hv,rfl⟩⟩
  apply cone_support hX hs
  intro e
  choose Q hQ h using simplex_cone hX hne R hR w e
  refine ⟨∏ j, Q j,Finset.prod_ne_zero_iff.mpr (fun j _ => hQ j),?_⟩
  rintro z hz ⟨v,hv,he⟩ t
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  let a := ∑ i, z i * star (z i)
  have ha : a ≠ 0 := sum_mul_star_ne_zero hz
  have hb : star (z j) ≠ 0 := by simpa using hj
  have he' : t • z ∘ e = fun i => (t * a / star (z j)) * R (blend w v) (e i,j) := by
    funext i
    rw [he]
    change t * z (e i) = t * a / star (z j) * (z (e i) * star (z j) / a)
    field_simp
  rw [he']
  exact h j v hv _

lemma finite_supports {ι : Type} [Finite ι] (T : ι → Set (HSpace n))
    (ht : ∀ i, ∃ Y ⊆ X, SmallSupport n r Y ∧ T i ⊆ Y) :
    ∃ Y ⊆ X, SmallSupport n r Y ∧ ∀ i, T i ⊆ Y := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ Y ⊆ X, SmallSupport n r Y ∧ ∀ i ∈ s, T i ⊆ Y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,small_empty _ _,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨Y,hy,hY,h⟩ := ih
      obtain ⟨Z,hz,hZ,k⟩ := ht i
      refine ⟨Y ∪ Z,union_subset hy hz,small_union hY hZ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact k.trans subset_union_right
      exact (h _ hj').trans subset_union_left
  simpa using aux Finset.univ

end
end NormalSelection


namespace NormalSelection
open OMA.S_wp_hodge_conjecture HodgeSupport HodgeSubdivision
open SingleCocycle CoordinateCriteria PolynomialDescent Incidence Set Metric
noncomputable section
variable {n d r : ℕ} {X U : Set (HSpace n)}

def rebuilt (R : C(HSpace n,HSpace n)) (f : HSpace n → HSpace n) (r : ℕ) :=
  Finsupp.linearCombination ℚ (fun s : Simplex r (HSpace n) =>
    Finsupp.single (R.comp (snap f s)) (1 : ℚ))

lemma rebuilt_cycle (R : C(HSpace n,HSpace n)) (f : HSpace n → HSpace n)
    (c : Chain r (HSpace n)) (h : IsCycle c) : IsCycle (rebuilt R f r c) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r c = 0 at h
    change boundary r (rebuilt R f (r+1) c) = 0
    have eq : ((boundary r).comp (rebuilt R f (r + 1))) c =
        ((rebuilt R f r).comp (boundary r)) c := by
      refine extend_at_basis c fun s _ => ?_
      simp only [LinearMap.comp_apply, rebuilt, Finsupp.linearCombination_single, one_smul,
        boundary_single, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : simplexFace (R.comp (snap f s)) i = R.comp (snap f (simplexFace s i)) :=
        ContinuousMap.ext fun t => congrArg R (snap_face f s i t)
      rw [he]
    simpa [LinearMap.comp_apply, h] using eq

/-- A single algebraic subset of complex dimension at most r carries the
entire degree-r rational singular homology of a smooth projective X. -/
theorem universal (hX : SmoothProj n d X) (r : ℕ) :
    ∃ Y ⊆ X, SmallSupport n r Y ∧
      ∀ c : Chain r (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain r (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (r+1) (HSpace n), ChainIn X b ∧ boundary r b = c-a := by
  classical
  obtain ⟨U,ho,hu,R,hR,hr,hbest⟩ := neighborhood hX
  have hc := compact_projective hX.1
  obtain ⟨ρ,hρ,hU⟩ := hc.exists_thickening_subset_open ho hu
  obtain ⟨M,_,hM,hcover⟩ := hc.finite_cover_balls (by linarith : 0 < ρ/3)
  let A := insert (0 : HSpace n) M
  have : Finite A := hM.insert _
  have ex (x : HSpace n) : ∃ y : A, x ∈ X → dist y.val x < ρ/3 := by
    by_cases hx : x ∈ X
    · obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨⟨y,Set.mem_insert_of_mem _ hy⟩,fun _ => (dist_comm y x).trans_lt hxy⟩
    exact ⟨⟨0,Set.mem_insert _ _⟩,fun h => (hx h).elim⟩
  choose g hg using ex
  let f : HSpace n → HSpace n := fun x => (g x).val
  let T (w : Fin (r+1) → A) := {x | ∃ t,
    blend (fun i => (w i).val) t ∈ U ∧ R (blend (fun i => (w i).val) t) = x}
  have ht (w) : ∃ Y ⊆ X, SmallSupport n r Y ∧ T w ⊆ Y := by
    obtain ⟨Y,hy,ha,h⟩ := simplex_support hX.1 hX.2.1.nonempty R hr hbest (fun i => (w i).val)
    exact ⟨Y,hy,ha,by rintro _ ⟨v,hv,rfl⟩;exact h v hv⟩
  obtain ⟨Y,hy,ha,hY⟩ := finite_supports T ht
  refine ⟨Y,hy,ha,?_⟩
  intro c hcx hz
  obtain ⟨a,hax,hz',hfin,b,hb,he⟩ := fine_cycle c hcx hz (by linarith : 0 < ρ/3)
  have hx (s) (hs : a s ≠ 0) := thin_slide hρ hU R hr f hg s (hax s hs) (hfin s hs)
  have h1 (s) (hs : a s ≠ 0) (u : BarySimplex r) :
      slide R f r s (_root_.stdSimplex.vertex 1,u) = s u := by
    simpa [slide,_root_.stdSimplex.vertex] using hR _ (hax s hs u)
  obtain ⟨b',hb',he'⟩ := moving_vertices (slide R f) (slide_face R f) a hz' hx h1
  refine ⟨rebuilt R f r a,?_,rebuilt_cycle R f a hz',b+b',(chainsIn X _).add_mem hb hb',?_⟩
  · apply supported_extension
    intro s hs
    refine supported_single (fun u => ?_) _
    have hu' : snap f s u ∈ U :=
      hU (mem_thickening_iff.mpr ⟨s u,hax s hs u,(near_snap f hg s (hax s hs)
        (hfin s hs) u).trans_lt (by linarith)⟩)
    exact hY (fun i => g (s (_root_.stdSimplex.vertex i))) ⟨u,hu',rfl⟩
  · rw [map_add,he,he',sub_add_sub_cancel]
    unfold rebuilt
    congr 3
    funext s
    congr 1
    apply ContinuousMap.ext
    intro t
    simp [slide,_root_.stdSimplex.vertex]

end
end NormalSelection

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2.H2 := by
  intro n d X hX k _ _ c hc hz
  obtain ⟨Y,hY,hs,h⟩ := NormalSelection.universal hX (2*k)
  exact ⟨Y,hY,hs,h c hc hz⟩
