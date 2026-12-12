import OMAStatements.S_wp_hodge_conjecture
import Mathlib
-- Reduction wp-hodge-conjecture.R3 of Hodge conjecture
-- Credit: @mt211211
-- Separate the existence of approximate polynomial relations on finitely
-- many projections from the topology of a neighbourhood of an algebraic set.
-- Compactness gives exact relations in a limit without requiring bounds on
-- the numbers of simplices, coefficients or derivatives of representatives.
-- A nonzero homogeneous relation cuts the number of avoiding forms by one.
-- Iteration produces the k+1 forms required by SmallSupport.
-- Conversely, the Nullstellensatz and a graded dimension count show the
-- approximation condition is necessary, even with zero residual.
-- H1 is the compatible triangulation input (Hironaka, Triangulations of
-- algebraic sets, Proc. Sympos. Pure Math. 29, 1975). H2 remains open.

namespace OMA.R_wp_hodge_conjecture_R3

open OMA.S_wp_hodge_conjecture MvPolynomial Set Metric TopologicalSpace
open scoped Topology

/-- Compatible triangulation of a compact projective algebraic pair.
After barycentric subdivision the subcomplex is full on its vertices S.
Only the barycentric coordinates and the inverse on each simplex are needed.
They may be extended off the compact sets coordinatewise by Tietze. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
  ∃ N : ℕ, ∃ S : Finset (Fin N), ∃ φ : C(HSpace n, Fin N → ℝ),
  ∃ ψ : C(Fin N → ℝ, HSpace n),
    (∀ x ∈ X, (∀ i, 0 ≤ φ x i) ∧ (∑ i, φ x i) = 1 ∧ ψ (φ x) = x) ∧
    (∀ y ∈ Y, ∑ i ∈ S, φ y i = 1) ∧
    ∀ x ∈ X, ∀ u : Fin N → ℝ, (∀ i, 0 ≤ u i) → (∑ i, u i) = 1 →
      (∀ i, φ x i = 0 → u i = 0) →
      ψ u ∈ X ∧ ((∀ i, i ∉ S → u i = 0) → ψ u ∈ Y)

/-- The finite approximation problem. The degree is fixed before the projections
and the tolerance. On each projected image, one homogeneous polynomial with a
unit coefficient vector must be uniformly small. The chain and every polynomial
may change with the finite list and the tolerance. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ t : ℕ,
    ∃ e : Module.Basis (Fin t) ℂ (homogeneousSubmodule (Fin (k + 2)) ℂ m),
    ∀ F : Finset (Fin (k + 2) → Fin (n + 1) → ℂ), ∀ ε : ℝ, 0 < ε →
    ∃ a : Chain (2 * k) (HSpace n), ChainIn X a ∧ IsCycle a ∧
      (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ∧
      ∀ L ∈ F, ∃ q : Fin t → ℂ, ‖q‖ = 1 ∧
        ∀ s, a s ≠ 0 → ∀ u, ∀ z : Fin (n + 1) → ℂ, ‖z‖ = 1 → projPt z = s u →
          ‖∑ i, q i * eval (fun j => ∑ l, L j l * z l) (e i).val‖ ≤ ε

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

lemma exact_on_small {n k : ℕ} {Y : Set (HSpace n)} (hy : SmallSupport n k Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : ℕ,
    ∃ e : Module.Basis (Fin t) ℂ (homogeneousSubmodule (Fin (k + 2)) ℂ m),
    ∀ L : Fin (k+2) → Fin (n+1) → ℂ, ∃ q : Fin t → ℂ, ‖q‖ = 1 ∧
    ∀ z, z ≠ 0 → projPt z ∈ Y →
      (∑ i, q i * eval (fun j => ∑ l, L j l * z l) (e i).val) = 0 := by
  obtain ⟨m, hm, h⟩ := uniform_relations Y hy
  let V := homogeneousSubmodule (Fin (k+2)) ℂ m
  have : Module.Finite ℂ ↥V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let e := Module.finBasis ℂ ↥V
  refine ⟨m, hm, finrank ℂ ↥V, e, fun L => ?_⟩
  obtain ⟨p, hp, hne, hz⟩ := h L
  let v : ↥V := ⟨p,hp⟩
  let u := e.equivFun v
  have hu : u ≠ 0 := by
    intro h0
    have hv : v = 0 := e.equivFun.injective (by rw [map_zero]; exact h0)
    exact hne (congrArg Subtype.val hv)
  let a : ℂ := (↑‖u‖ : ℂ)⁻¹
  refine ⟨a • u, ?_, fun z hn hyz => ?_⟩
  · rw [norm_smul, show ‖a‖ = ‖u‖⁻¹ by simp [a], inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · have heq : e.equivFun.symm (a • u) = a • v := by
      rw [map_smul, show u = e.equivFun v from rfl, LinearEquiv.symm_apply_apply]
    rw [Module.Basis.equivFun_symm_apply] at heq
    have he := congrArg (fun w : ↥V => eval (fun j => ∑ l, L j l * z l) w.val) heq
    simpa only [Submodule.coe_sum, SetLike.val_smul, map_sum, smul_eval,
      show v.val = p from rfl, hz z hn hyz, mul_zero] using he

/-- The approximation problem is necessary. A single supported representative
works for every finite family at once and the residual is zero. -/
lemma converse (ht : type_of% @OMA.S_wp_hodge_conjecture.main) : H2 := by
  intro n d X hX k hk c hXc hcs hcy hper
  obtain ⟨Y, hy, hs, a, ha, hc, hb⟩ := ht n d X hX k hk c hXc hcs hcy hper
  obtain ⟨m, hm, t, e, h⟩ := exact_on_small hs
  refine ⟨m, hm, t, e, fun F ε hε => ⟨a, fun s h' u => hy (ha s h' u), hc, hb, ?_⟩⟩
  intro L _
  obtain ⟨q, hq, hL⟩ := h L
  refine ⟨q, hq, fun s h' u z hz he => ?_⟩
  rw [hL z (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) (by rw [he]; exact ha s h' u),
    norm_zero]
  exact hε.le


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

/-- Use one ultrafilter for all finite lists and tolerances. A failure of
concentration in an open set would produce a point outside it in the limit. -/
lemma concentrate {I B D : Type} [TopologicalSpace B] [CompactSpace B]
    [TopologicalSpace D] [CompactSpace D] (R : Set D → Prop) (hR : Monotone R)
    (f : I → B → D → ℝ) (hc : ∀ i, Continuous fun q : B × D => f i q.1 q.2)
    (ha : ∀ F : Finset I, ∀ ε : ℝ, 0 < ε → ∃ b, R {z | ∀ i ∈ F, f i b z ≤ ε}) :
    ∃ b, ∀ U : Set D, IsOpen U → {z | ∀ i, f i b z ≤ 0} ⊆ U → R U := by
  classical
  let J := Finset I × ℝ
  let u : Ultrafilter J := Ultrafilter.of atTop
  choose b hb using fun j : J => ha j.1 (1 / (|j.2| + 1)) (by positivity)
  have hb' : Tendsto b u (𝓝 (u.map b).lim) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  refine ⟨(u.map b).lim, fun U hU hs => ?_⟩
  by_contra h
  have bad (j : J) : ∃ z, (∀ i ∈ j.1, f i (b j) z ≤ 1 / (|j.2| + 1)) ∧ z ∉ U := by
    by_contra! hf
    exact h (hR (show {z | ∀ i ∈ j.1, f i (b j) z ≤ 1 / (|j.2| + 1)} ⊆ U from
      fun z hz => hf z hz) (hb j))
  choose z hz hout using bad
  have hz' : Tendsto z u (𝓝 (u.map z).lim) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  apply hU.isClosed_compl.mem_of_tendsto hz' (Eventually.of_forall hout)
  apply hs
  intro i
  by_contra! hi
  obtain ⟨δ, hδ, hlt⟩ := exists_between hi
  have hev : ∀ᶠ j : J in u, ({i}, 1 / δ) ≤ j :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le atTop)
  have hle := le_of_tendsto ((hc i).continuousAt.tendsto.comp (hb'.prodMk_nhds hz'))
    (b := δ) (by
      filter_upwards [hev] with j hj
      refine (hz j i (hj.1 (Finset.mem_singleton_self _))).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < |j.2| + 1), mul_comm]
      exact (div_le_iff₀ hδ).mp (hj.2.trans (by linarith [le_abs_self j.2])))
  exact hlt.not_ge hle

lemma nonzero_polynomial {k m t : ℕ}
    (e : Module.Basis (Fin t) ℂ (homogeneousSubmodule (Fin (k + 2)) ℂ m))
    (q : ↥(sphere (0 : Fin t → ℂ) 1)) :
    ∃ p : MvPolynomial (Fin (k + 2)) ℂ, p.IsHomogeneous m ∧ p ≠ 0 ∧
      ∀ z, eval z p = ∑ i, q.val i * eval z (e i).val := by
  refine ⟨(e.equivFun.symm q.val).val, (e.equivFun.symm q.val).property, ?_, ?_⟩
  · intro hz
    have h : q.val = 0 :=
      e.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hz)
    have := q.property
    simp [h] at this
  · intro z
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum]
    simp [smul_eval]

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

lemma pushed_cycle {E : Type} [TopologicalSpace E] (f : C(E,E))
    {r : ℕ} (c : Chain r E) (h : IsCycle c) :
    IsCycle (Finsupp.linearCombination ℚ
      (fun s : Simplex r E => Finsupp.single (f.comp s) (1 : ℚ)) c) := by
  cases r with
  | zero => trivial
  | succ r =>
    let T := fun p => Finsupp.linearCombination ℚ
      (fun s : Simplex p E => Finsupp.single (f.comp s) (1 : ℚ))
    change boundary r c = 0 at h
    change boundary r (T (r + 1) c) = 0
    have eq : ((boundary r).comp (T (r + 1))) c = ((T r).comp (boundary r)) c := by
      refine extend_at_basis c fun s _ => ?_
      simp only [LinearMap.comp_apply, T, Finsupp.linearCombination_single, one_smul,
        boundary_single, map_sum, map_smul]
      rfl
    simpa [LinearMap.comp_apply, h] using eq

set_option maxHeartbeats 1200000 in
lemma prism_homology {E : Type} [TopologicalSpace E] {X U Y : Set E}
    (H : C(BarySimplex 1 × E, E))
    (hx : ∀ t, ∀ x ∈ U, H (t,x) ∈ X)
    (h₁ : ∀ x ∈ U, H (_root_.stdSimplex.vertex 1,x) = x)
    (h₀ : ∀ x ∈ U, H (_root_.stdSimplex.vertex 0,x) ∈ Y)
    {r : ℕ} (c : Chain r E) (hc : ChainIn U c) (hcy : IsCycle c) :
    ∃ a : Chain r E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (r + 1) E, ChainIn X b ∧ boundary r b = c - a := by
  classical
  let e : C(E,E) := ⟨fun x => H (_root_.stdSimplex.vertex 0,x),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T := fun p => Finsupp.linearCombination ℚ
    (fun s : Simplex p E => Finsupp.single (e.comp s) (1 : ℚ))
  let h := fun (p j : ℕ) (i : Fin (p + 1)) => if i.val < j then (0 : Fin 2) else 1
  let M := fun (p : ℕ) (s : Simplex p E) (j : ℕ) =>
    (⟨fun t => H (_root_.stdSimplex.map (h p j) t, s t),
      H.continuous.comp ((_root_.stdSimplex.continuous_map _).prodMk s.continuous)⟩ :
        Simplex p E)
  let P := fun (p : ℕ) (s : Simplex p E) (i : Fin (p + 1)) =>
    (⟨fun t => H (_root_.stdSimplex.map (h (p+1) (i.val+1)) t,
        s (_root_.stdSimplex.map i.predAbove t)),
      H.continuous.comp ((_root_.stdSimplex.continuous_map _).prodMk
        (s.continuous.comp (_root_.stdSimplex.continuous_map _)))⟩ : Simplex (p+1) E)
  let B := fun p => Finsupp.linearCombination ℚ (fun s : Simplex p E =>
    ∑ i : Fin (p + 1), ((-1 : ℚ) ^ i.val) • Finsupp.single (P p s i) (1 : ℚ))
  have spec (p : ℕ) (s : Simplex p E) (i : Fin (p + 1)) :
      simplexFace (P p s i) i.castSucc = M p s i.val ∧
      simplexFace (P p s i) i.succ = M p s (i.val + 1) := by
    obtain ⟨ha,hb,hd,he⟩ := special_faces i
    constructor
    · apply ContinuousMap.ext
      intro t
      change H (_root_.stdSimplex.map (h (p+1) (i.val+1))
        (_root_.stdSimplex.map i.castSucc.succAbove t),
        s (_root_.stdSimplex.map i.predAbove (_root_.stdSimplex.map i.castSucc.succAbove t))) = _
      rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply, ha,
        _root_.stdSimplex.map_id_apply, show h (p+1) (i.val+1) ∘ i.castSucc.succAbove =
          h p i.val from hd]
      rfl
    · apply ContinuousMap.ext
      intro t
      change H (_root_.stdSimplex.map (h (p+1) (i.val+1))
        (_root_.stdSimplex.map i.succ.succAbove t),
        s (_root_.stdSimplex.map i.predAbove (_root_.stdSimplex.map i.succ.succAbove t))) = _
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
  have ends (p : ℕ) (s : Simplex p E) (hs : ∀ t, s t ∈ U) :
      M p s 0 = s ∧ M p s (p+1) = e.comp s := by
    constructor
    · apply ContinuousMap.ext
      intro t
      change H (_root_.stdSimplex.map (h p 0) t, s t) = s t
      rw [show h p 0 = fun _ => 1 from funext fun i => if_neg (Nat.not_lt_zero _),
        constant_time, h₁ _ (hs t)]
    · apply ContinuousMap.ext
      intro t
      change H (_root_.stdSimplex.map (h p (p+1)) t, s t) = _
      rw [show h p (p+1) = fun _ => 0 from funext fun i => if_pos i.isLt, constant_time]
      rfl
  refine ⟨T r c, ?_, pushed_cycle e c hcy, B r c, ?_, ?_⟩
  · exact supported_extension c _ fun s hs => supported_single (fun t => h₀ _ (hc s hs t)) _
  · refine supported_extension c _ fun s hs => supported_sum _ _ fun i _ => ?_
    rw [Finsupp.smul_single]
    exact supported_single (fun t => hx _ _ (hc s hs _)) _
  · cases r with
    | zero =>
      change ((boundary 0).comp (B 0)) c = ((LinearMap.id : Chain 0 E →ₗ[ℚ] Chain 0 E) - T 0) c
      apply extend_at_basis
      intro s hs
      obtain ⟨ha,hb⟩ := ends 0 s (hc s hs)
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
        obtain ⟨ha,hb⟩ := ends (p+1) s (hc s hs)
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

/-- Above half the barycentric mass on S, renormalization on S gives the
required deformation. Clamping the denominator extends the formula globally. -/
lemma shrink {n : ℕ} (h : H1) (X Y : Set (HSpace n)) (hx : ProjAlg n X)
    (hy : Y ⊆ X) (ha : ProjAlg n Y) :
    ∃ U : Set (HSpace n), IsOpen U ∧ Y ⊆ U ∧
    ∃ H : C(BarySimplex 1 × HSpace n, HSpace n),
      (∀ t, ∀ x ∈ X ∩ U, H (t,x) ∈ X) ∧
      (∀ x ∈ X ∩ U, H (_root_.stdSimplex.vertex 1,x) = x) ∧
      (∀ x ∈ X ∩ U, H (_root_.stdSimplex.vertex 0,x) ∈ Y) := by
  obtain ⟨N, S, φ, ψ, hφ, hs, hψ⟩ := h n X Y hx hy ha
  let w := fun x => ∑ i ∈ S, φ x i
  have hw : Continuous w :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp φ.continuous
  let U := {x | 1/2 < w x}
  let v := fun x i => if i ∈ S then φ x i / max (1/2) (w x) else 0
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S
    · simp only [v, if_pos hi]
      exact ((continuous_apply i).comp φ.continuous).div (continuous_const.max hw)
        (fun x => ne_of_gt (lt_max_of_lt_left (by norm_num)))
    · simp only [v, if_neg hi]
      exact continuous_const
  have hv' (x : HSpace n) (h : x ∈ X ∩ U) :
      (∀ i, 0 ≤ v x i) ∧ (∑ i, v x i) = 1 ∧ (∀ i, φ x i = 0 → v x i = 0) := by
    have hlt : 1/2 < w x := h.2
    have hpos : 0 < w x := by linarith
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [v, max_eq_right hlt.le]
      split
      · exact div_nonneg ((hφ x h.1).1 i) hpos.le
      · exact le_rfl
    · simp only [v, max_eq_right hlt.le, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
      exact div_self hpos.ne'
    · simp [v, hi]
  let G := fun (t : BarySimplex 1) (x : HSpace n) =>
    fun i => t.val 0 * v x i + t.val 1 * φ x i
  have hg : Continuous fun p : BarySimplex 1 × HSpace n => G p.1 p.2 := by
    apply continuous_pi
    intro i
    exact (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (hv.comp continuous_snd))).add
      (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (φ.continuous.comp continuous_snd)))
  refine ⟨U, isOpen_lt continuous_const hw, fun y hyy => ?_,
    ⟨fun p => ψ (G p.1 p.2), ψ.continuous.comp hg⟩, ?_, ?_, ?_⟩
  · change 1/2 < w y
    rw [show w y = 1 from hs y hyy]
    norm_num
  · intro t x hxu
    obtain ⟨hv₀,hv₁,hv₂⟩ := hv' x hxu
    obtain ⟨h₀,h₁,_⟩ := hφ x hxu.1
    refine (hψ x hxu.1 (G t x) (fun i => add_nonneg (mul_nonneg (t.property.1 _) (hv₀ i))
      (mul_nonneg (t.property.1 _) (h₀ i))) ?_ ?_).1
    · simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, hv₁, mul_one]
      exact (Fin.sum_univ_two t.val).symm.trans t.property.2
    · intro i hi
      simp [G, hi, hv₂ i hi]
  · intro x hxu
    change ψ (G (_root_.stdSimplex.vertex 1) x) = x
    rw [show G (_root_.stdSimplex.vertex 1) x = φ x by
      funext i; simp [G, _root_.stdSimplex.vertex]]
    exact (hφ x hxu.1).2.2
  · intro x hxu
    change ψ (G (_root_.stdSimplex.vertex 0) x) ∈ Y
    rw [show G (_root_.stdSimplex.vertex 0) x = v x by
      funext i; simp [G, _root_.stdSimplex.vertex]]
    obtain ⟨hv₀,hv₁,hv₂⟩ := hv' x hxu
    exact (hψ x hxu.1 (v x) hv₀ hv₁ hv₂).2 fun i hi => by simp [v, hi]

theorem main : H1 → H2 → type_of% @OMA.S_wp_hodge_conjecture.main := by
  classical
  intro htop happ n d X hX k hkd c hc hsm hcy hper
  obtain ⟨m, hm, t, e, ha⟩ := happ n d X hX k hkd c hc hsm hcy hper
  obtain ⟨E, he, hx⟩ := hX.1
  let D := {z : Fin (n + 1) → ℂ | ‖z‖ = 1 ∧ ∀ p ∈ E, eval z p = 0}
  let I := Fin (k + 2) → Fin (n + 1) → ℂ
  let S := sphere (0 : Fin t → ℂ) 1
  let B := I → ↥S
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp (compact_lifts E)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let π : ↥D → HSpace n := fun z => projPt z.val
  have hnz (z : ↥D) : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property.1]; norm_num)
  have hπ : Continuous π := project_continuous _ continuous_subtype_val hnz
  have hπX (z : ↥D) : π z ∈ X := (hx _).mpr ⟨z.val, hnz z, rfl, z.property.2⟩
  let R := fun A : Set ↥D =>
      ∃ a : Chain (2 * k) (HSpace n), ChainIn (π '' A) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a
  have hr : Monotone R := by
    rintro A A' h ⟨a, ha', hc', hb⟩
    exact ⟨a, fun s hs u => image_mono h (ha' s hs u), hc', hb⟩
  let f : I → B → ↥D → ℝ := fun L b z =>
    ‖∑ i, (b L).val i * eval (fun j => ∑ l, L j l * z.val l) (e i).val‖
  have hf (L : I) : Continuous fun v : B × ↥D => f L v.1 v.2 := by
    apply Continuous.norm
    apply continuous_finsetSum
    intro i _
    refine Continuous.mul ?_ ((continuous_eval (e i).val).comp ?_)
    · exact (continuous_apply i).comp
        (continuous_subtype_val.comp ((continuous_apply L).comp continuous_fst))
    · exact continuous_pi fun j => continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((continuous_apply l).comp (continuous_subtype_val.comp continuous_snd))
  have htest (F : Finset I) (ε : ℝ) (hε : 0 < ε) :
      ∃ b, R {z | ∀ L ∈ F, f L b z ≤ ε} := by
    let L₀ : I := 0
    obtain ⟨a, hax, hac, hb, hp⟩ := ha (insert L₀ F) ε hε
    choose q hq hq' using hp
    let b : B := fun L =>
      if h : L ∈ insert L₀ F then ⟨q L h, by simp [S, hq L h]⟩
      else ⟨q L₀ (Finset.mem_insert_self _ _), by simp [S, hq]⟩
    refine ⟨b, a, ?_, hac, hb⟩
    intro s hs u
    obtain ⟨z, hz, hzs, hEz⟩ := (hx _).mp (hax s hs u)
    obtain ⟨w, hw, hEw, hwz⟩ := unit_lift E he z hz hEz
    refine ⟨⟨w, hw, hEw⟩, ?_, hwz.trans hzs⟩
    intro L hL
    have hin : L ∈ insert L₀ F := Finset.mem_insert_of_mem hL
    simpa only [f, b, dif_pos hin] using hq' L hin s hs u w hw (hwz.trans hzs)
  obtain ⟨b, hlimit⟩ := concentrate R hr f hf htest
  choose p hph hpn hpe using fun L => nonzero_polynomial e (b L)
  choose g hgh hge using fun L => eval_linear L (p L) (hph L)
  let Y := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ r ∈ E ∪ range g, eval z r = 0}
  have hy : Y ⊆ X := by
    rintro x ⟨z, hz, hxz, h⟩
    exact (hx x).mpr ⟨z, hz, hxz, fun r hr' => h r (.inl hr')⟩
  have halg : ProjAlg n Y := by
    refine ⟨E ∪ range g, ?_, fun _ => Iff.rfl⟩
    rintro r (hr' | ⟨L, rfl⟩)
    · exact he r hr'
    · exact ⟨m, hgh L⟩
  have hsmall : SmallSupport n k Y := by
    refine (small_iff halg).mpr ⟨m, hm, ?_⟩
    intro L
    refine ⟨p L, hph L, hpn L, ?_⟩
    rintro z hz ⟨w, hw, hwz, hgw⟩
    obtain ⟨α, _, hα⟩ := (projPt_eq_iff hz hw).mp hwz.symm
    rw [← hge, show z = α • w from funext hα, homogeneous_scale (hgh L),
      hgw _ (.inr (mem_range_self L)), mul_zero]
  obtain ⟨U, hU, hu, H, hHX, h1, h0⟩ := shrink htop X Y hX.1 hy halg
  have hsub : {z | ∀ L, f L b z ≤ 0} ⊆ π ⁻¹' U := by
    intro z hz
    apply hu
    refine ⟨z.val, hnz z, rfl, ?_⟩
    rintro r (hr' | ⟨L, rfl⟩)
    · exact z.property.2 r hr'
    · rw [hge, hpe]
      exact norm_le_zero_iff.mp (hz L)
  obtain ⟨a, ha', hca, b₁, hb₁, he₁⟩ := hlimit _ (hU.preimage hπ) hsub
  have hau : ChainIn (X ∩ U) a := by
    intro s hs u
    obtain ⟨z, hz, heq⟩ := ha' s hs u
    exact heq ▸ (show π z ∈ X ∩ U from ⟨hπX z, hz⟩)
  obtain ⟨a', haY, hc', b₂, hb₂, he₂⟩ := prism_homology H hHX h1 h0 a hau hca
  refine ⟨Y, hy, hsmall, a', haY, hc', b₁ + b₂, ?_, ?_⟩
  · intro s hs u
    by_cases h : b₁ s = 0
    · exact hb₂ s (by simpa [Finsupp.add_apply, h] using hs) u
    · exact hb₁ s h u
  · rw [map_add, he₁, he₂, sub_add_sub_cancel]

end OMA.R_wp_hodge_conjecture_R3
