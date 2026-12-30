/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ResidueExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyExponent
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound
import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps
import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes

/-! # Uniform primary exponent on a split open arithmetic family -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) {ℓ d : ℕ}
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0)

include hs ht hp hσ in
omit [IsIntegral X] [IsIntegral A] in
/-- At a single Frobenius class the proper bound applies whenever the
restriction to this particular fibre is unramified at infinity. -/
theorem nsmul_zero_of_fibreUnits {Q : Type*} [Group Q] [TopologicalSpace Q]
    {b : Spec (.of Ω) ⟶ S} {δ : π₁ᵉᵗ(b) →ₜ* Q} {c : Q}
    (h : BoundsFibreFrobenius (Multiplicative T) f b δ c ℓ d)
    {E : Type u} [Field E] [Finite E] (t : Spec (.of E) ⟶ A) (γ : π₁ᵉᵗ(b))
    (hγ : IsFieldFrobenius b ((t ≫ j) ≫ f) γ) (hc : IsConj c (δ γ))
    (hu : FibreUnits r f j θ ((t ≫ j) ≫ f)) :
    ℓ ^ d • θ (fieldClass (j ≫ f ≫ r) t) = 0 := by
  obtain ⟨Y, _, q, _, _, _, i, u, _, χ, a, hi, hv, _, _, hχ, hr, _, he⟩ :=
    exists_open_fibre_character r f j θ ht s hs t hu (hσ _)
  obtain ⟨m, hm⟩ := uniform_primary_order (ℓ := ℓ) χ (by
    intro g
    obtain ⟨y, hy⟩ := hr g
    rw [hy]
    exact hp y)
  have h1 := h.arithmetic (L := AlgebraicClosure E) ((t ≫ j) ≫ f) γ hγ hc q i hi u hv χ hχ m hm a
  rw [← he, ← toAdd_pow, h1]
  rfl

variable (hS : IsRegular S)

include hS r in
omit [IsSeparated r] [QuasiCompact r] [IsProper f] [QuasiCompact j] in
theorem open_family_surjective (z : Spec (.of Ω) ⟶ A) :
    Function.Surjective ((fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := (f ≫ r).arithmetic_locallyNoetherian
  have := isNormal_of_isRegular X (isRegular_of_smooth f inferInstance hS)
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  exact (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f (z ≫ j)).comp
    (fundamentalGroupHom_surjective_of_isOpenImmersion j z)

variable [IsDominant r] (hu : IsUnit (ℓ : Γ(S, ⊤)))

include hS hs ht hp hσ hu in
/-- The split boundary contributes a factor of the order of the
residue units before the Frobenius congruence is imposed. -/
theorem exists_split_exponent_of_bound (hℓ : ℓ.Prime) (hθ : Continuous θ)
    (hb : HasSplitBoundary f j)
    (z : Spec (.of Ω) ⟶ A)
    (h : HasFrobeniusBoundQuotient.{u, v} f ((z ≫ j) ≫ f) ℓ d) :
    ∃ m : ℕ, ∀ a, ℓ ^ m • θ a = 0 := by
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := h
  let g := (fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)
  let ρ := δ.comp g
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hA := isRegular_of_smooth (j ≫ f) inferInstance hS
  have : Surjective f := ⟨fun y ↦ ⟨j (s y), congrArg (fun v ↦ v y) hs⟩⟩
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  have hℓA : IsUnit (ℓ : Γ(A, ⊤)) := by simpa only [map_natCast] using hu.map (j ≫ f).appTop.hom
  obtain ⟨a, ha⟩ := (hδ.comp (open_family_surjective r f j hS z)) c
  refine exists_exponent_of_residue_multiple (j ≫ f ≫ r) hA z hℓA θ hθ hp (d := d) hℓ
    (ρ ⁻¹' {c}) ((isOpen_discrete _).preimage ρ.continuous) ⟨a, ha⟩ ?_
  intro E _ _ t γ hγ hc
  have hc' : δ (g γ) = c := hc
  let N := Nat.card E - 1
  have hp' (a) : ∃ m : ℕ, ℓ ^ m • (N • θ) a = 0 := by
    obtain ⟨m, hm⟩ := hp a
    exact ⟨m, (smul_comm (ℓ ^ m) N (θ a)).trans (by rw [hm, smul_zero])⟩
  have hσ' {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S) :
      (N • θ) (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0 := by
    rw [AddMonoidHom.smul_apply, hσ, smul_zero]
  exact nsmul_zero_of_fibreUnits r f j s hs ht (N • θ) hp' hσ' (hbound _) t _
    ((hγ.map j).map f) (hc' ▸ IsConj.refl _)
    (fibreUnits_nsmul_of_split r f j θ hb hℓ hu hθ hp _)

open CategoryTheory.Limits

include hS hs ht hp hσ hu in
/-- A primary character vanishing on the section of an open
family with split boundary has bounded exponent, for every invertible prime. -/
theorem exists_split_exponent (hℓ : ℓ.Prime) (hθ : Continuous θ)
    (hb : HasSplitBoundary f j) :
    ∃ m : ℕ, ∀ a, ℓ ^ m • θ a = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hf (V : S.Opens) (_hv : genericPoint S ∈ V) [IsIntegral V.toScheme] :
      IsNormalIntegral V.toScheme ∧ ∃ a : V.toScheme, Finite (V.toScheme.residueField a) := by
    have := (V.ι ≫ r).arithmetic_jacobson
    obtain ⟨a, _, h⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty (α := V.toScheme)) isClosed_univ.isLocallyClosed
    have := isNormal_of_isRegular _ (hS.restrict V)
    exact ⟨IsNormalIntegral.of_stalks _ (IsNormal.stalk_normal (X := V.toScheme)),
      a, (V.ι ≫ r).arithmetic_finite_residueField ⟨a, h⟩⟩
  obtain ⟨U, hU, ha, _, _, d, h⟩ :=
    Curves.exists_curve_family_frobenius_bound_of_dense_finite_residue.{u, v} f ℓ hf
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense ⟨_, hU⟩)
  have hℓU : IsUnit (ℓ : Γ(U, ⊤)) := by simpa only [map_natCast] using hu.map U.ι.appTop.hom
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_isOpenImmersion (pullback.snd U.ι f)
  let g := pullback.fst U.ι f
  let i := pullback.snd U.ι f
  let l := pullback.snd j i
  let e := pullback.fst j i
  let t := pullback.lift (𝟙 _) (U.ι ≫ s ≫ j) (f := U.ι) (g := f)
    (by rw [Category.id_comp, Category.assoc, Category.assoc, hs, Category.comp_id])
  have htg : t ≫ g = 𝟙 _ := pullback.lift_fst _ _ _
  let u := pullback.lift (U.ι ≫ s) t (f := j) (g := i)
    ((Category.assoc ..).trans (pullback.lift_snd _ _ _).symm)
  have hu : u ≫ l ≫ g = 𝟙 _ := by
    rw [← Category.assoc, show u ≫ l = t from pullback.lift_snd _ _ _, htg]
  have : Nonempty ↥(pullback j i) := Nonempty.map u inferInstance
  have := isIntegral_of_isOpenImmersion l
  let M := mapClasses (l ≫ g ≫ U.ι ≫ r) (j ≫ f ≫ r) e
  let ψ := θ.comp M
  have hb' := hb.change (IsPullback.of_hasPullback U.ι f).flip (IsPullback.of_hasPullback j i)
  have hσ' {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ U) :
      ψ (fieldClass (l ≫ g ≫ U.ι ≫ r) (w ≫ u)) = 0 := by
    unfold ψ M
    rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc,
      show u ≫ e = U.ι ≫ s from pullback.lift_fst _ _ _, ← Category.assoc w]
    exact hσ (w ≫ U.ι)
  let z := (pullback j i).algClosedPointHom (Classical.arbitrary ↥(pullback j i))
  obtain ⟨n, hn⟩ := exists_split_exponent_of_bound (U.ι ≫ r) g l u hu ht ψ
    (fun a => hp (M a)) hσ' (hS.restrict U) hℓU hℓ
    (hθ.comp (continuous_mapClasses _ _ _)) hb' z
    (h t htg ((z ≫ l) ≫ g))
  refine ⟨n, fun a => DFunLike.congr_fun (show ℓ ^ n • θ = 0 from ?_) a⟩
  have hA := isRegular_of_smooth (j ≫ f) inferInstance hS
  have : Surjective f := ⟨fun y ↦ ⟨j (s y), congrArg (fun v ↦ v y) hs⟩⟩
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  obtain ⟨v, hv⟩ := Set.range_nonempty e
  refine eq_of_open_fieldClass _ _ (hθ.const_smul _) ((j ≫ f ≫ r).arithmetic_regular_iff.mp hA)
    _ continuous_const e.opensRange
    ((genericPoint_specializes v).mem_open e.opensRange.isOpen hv) ?_
  intro F _ _ x hx
  let y := IsOpenImmersion.lift e x hx
  have hy : y ≫ e = x := IsOpenImmersion.lift_fac _ _ _
  have h' := hn (fieldClass (l ≫ g ≫ U.ι ≫ r) y)
  unfold ψ M at h'
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, hy] at h'
  exact h'

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
