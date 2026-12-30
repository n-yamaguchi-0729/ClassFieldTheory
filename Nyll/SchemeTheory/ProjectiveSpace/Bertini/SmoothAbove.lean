/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.NonzeroFibre
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPrimeThroughPoints
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisorOpenGlue

/-! # Smoothness at prescribed closed points

A section with nonzero first jet at a closed base point over a perfect field
makes the universal family smooth over that parameter at the given point.
Properness lets us remove all bad parameters over the closed point at once.
The section may be chosen separately at each of finitely many points.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.ImmersionEvaluationSurjective

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, u})

/-- The slice given by a vector is cartesian over the corresponding parameter.
The universal divisor on that slice is the divisor of the vector. -/
theorem exists_parameterSlice (v : D.V) :
    ∃ (a : Fin (Module.finrank D.k D.V) → D.k) (r : D.X ⟶ D.parameterSpace),
      IsPullback r D.toBase D.parameterBaseMap (D.parameterPoint a) ∧
      r ≫ D.parameterProjection = 𝟙 D.X ∧
      D.divisor v = D.universalDivisor.comap r := by
  let a : Fin (Module.finrank D.k D.V) → D.k := fun i ↦ D.basis.repr v i
  have ha : ∑ i, a i • D.basis i = v := D.basis.sum_repr v
  have : IsIso (D.baseChangeToX D.k) := D.isIso_baseChangeToX D.k Function.bijective_id
  have hbase : D.baseChangeToX D.k ≫ D.toBase = D.baseChangeToSpec D.k := by
    have h := (D.isPullback_baseChange D.k).w
    have he : CommRingCat.ofHom (algebraMap D.k D.k) = 𝟙 (CommRingCat.of D.k) := rfl
    rwa [he, Spec.map_id, Category.comp_id] at h
  have hi : IsPullback (inv (D.baseChangeToX D.k)) D.toBase (D.baseChangeToSpec D.k)
      (𝟙 (Spec (.of D.k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [← hbase, IsIso.inv_hom_id_assoc, Category.comp_id]⟩
  refine ⟨a, inv (D.baseChangeToX D.k) ≫ D.fibreParameterMap D.k a, ?_, ?_, ?_⟩
  · have h := hi.paste_horiz (D.isPullback_fibreParameterMap D.k a)
    rwa [Category.id_comp] at h
  · rw [Category.assoc, D.fibreParameterMap_comp_parameterProjection, IsIso.inv_hom_id]
  rw [Scheme.IdealSheafData.comap_comp, ← D.specializedDivisor_eq_comap,
    D.specializedDivisor_self_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id, ha]

private theorem exists_notMem_divisor [AlgebraicGeometry.IsReduced D.X]
    (v : D.V) (hv : D.sectionOf v ≠ 0) :
    ∃ x : D.X, x ∉ (D.divisor v).support := by
  by_contra! h
  have he : (D.divisor v).support = ⊤ := top_le_iff.mp (fun x _ ↦ h x)
  have : IsIso (D.divisor v).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr (Scheme.IdealSheafData.support_eq_top_iff.mp he)
  apply hv
  apply (SectionsEqualizer.pullbackGlobalSections_bijective_of_isIso
    (D.divisor v).subschemeι D.L).injective
  rw [map_zero]
  exact (Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme D.X D.L
    (D.sectionOf v) (D.divisor v).subschemeι).mpr ⟨𝟙 _, Category.id_comp _⟩

private theorem mem_smoothLocus_zeroScheme_of_jet {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (z : (zeroScheme X L s).subscheme)
    (h : (L.presheaf.Γgerm ((zeroScheme X L s).subschemeι z)).hom s ∉
      maximalSqSmul L ((zeroScheme X L s).subschemeι z)) :
    z ∈ ((zeroScheme X L s).subschemeι ≫ f).smoothLocus := by
  obtain ⟨t, ht⟩ : ∃ t : L.sections, t.eval (op ⊤) = s :=
    ⟨Stacks.SheafOfModules.sectionsOfTopOfRingSheaf L s,
      Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top L s⟩
  subst ht
  have := isRegularLocalRing_stalk_of_smooth_over_field f
    ((zeroScheme X L (t.eval (op ⊤))).subschemeι z)
  exact (Stacks.SmoothAtJacobian.condition1_iff_mem_smoothLocus _ z).mp
    (smoothAt_zeroScheme_of_notMem_maximalSqSmul_of_perfectField L t _ z h)

variable [PerfectField D.k] [Smooth D.toBase] [IsProper D.toBase] [GeometricallyIntegral D.toBase]

/-- A single nonzero jet makes the parameters smooth above this point on
a nonempty open of the parameter space. -/
theorem exists_open_smooth_above (x : D.X) (hx : IsClosed ({x} : Set D.X))
    (v : D.V) (hv : (D.L.presheaf.Γgerm x).hom (D.sectionOf v) ∉ maximalSqSmul D.L x) :
    ∃ U : D.parameterBase.Opens, U.carrier.Nonempty ∧ U ≤ D.nonzeroFibreOpen ∧
      ∀ y : D.universalDivisorScheme, D.universalFamilyMap y ∈ U →
        (D.universalDivisor.subschemeι ≫ D.parameterProjection) y = x →
          y ∈ D.universalFamilyMap.smoothLocus := by
  have : AlgebraicGeometry.IsIntegral D.X :=
    GeometricallyIntegral.isIntegral_of_subsingleton D.toBase
  have : IsProper D.parameterBaseMap :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (AffineSpace.isPullback_map D.toBase).flip inferInstance
  have : IsProper D.universalFamilyMap :=
    inferInstanceAs (IsProper (D.universalDivisor.subschemeι ≫ D.parameterBaseMap))
  let π := D.universalDivisor.subschemeι ≫ D.parameterProjection
  let B := π ⁻¹' {x} ∩ (D.universalFamilyMap.smoothLocus : Set D.universalDivisorScheme)ᶜ
  have hB : IsClosed (D.universalFamilyMap '' B) :=
    D.universalFamilyMap.isClosedMap _
      ((hx.preimage π.continuous).inter D.universalFamilyMap.smoothLocus.isOpen.isClosed_compl)
  let W : D.parameterBase.Opens := ⟨_, hB.isOpen_compl⟩
  refine ⟨D.nonzeroFibreOpen ⊓ W, ?_, inf_le_left, fun y hy e ↦ ?_⟩
  · obtain ⟨a, r, hr, hπ, hd⟩ := D.exists_parameterSlice v
    obtain ⟨b, hb⟩ := D.exists_notMem_divisor v (fun hv0 ↦ hv (by
      rw [hv0, map_zero]; exact Submodule.zero_mem _))
    have ha : ∀ t : Spec (.of D.k), D.parameterPoint a t ∈ D.nonzeroFibreOpen := by
      intro t
      refine ⟨r b, ?_, ?_⟩
      · rw [hd, Scheme.IdealSheafData.support_comap] at hb
        exact hb
      rw [← Scheme.Hom.comp_apply, hr.w, Scheme.Hom.comp_apply]
      exact congrArg _ (Subsingleton.elim _ _)
    obtain ⟨i, hi⟩ : ∃ i : (D.divisor v).subscheme ⟶ D.universalDivisorScheme,
        IsPullback i (D.divisor v).subschemeι D.universalDivisor.subschemeι r := by
      rw [hd]
      exact ⟨_, (D.universalDivisor.isPullback_comap r).flip⟩
    have hs : IsPullback i ((D.divisor v).subschemeι ≫ D.toBase)
        D.universalFamilyMap (D.parameterPoint a) := hi.paste_vert hr
    have he : i ≫ π = (D.divisor v).subschemeι := by
      unfold π
      rw [← Category.assoc, hi.w, Category.assoc, hπ, Category.comp_id]
    let t : Spec (.of D.k) := IsLocalRing.closedPoint D.k
    refine ⟨_, ha t, ?_⟩
    rintro ⟨y, ⟨hxy, hn⟩, hy⟩
    obtain ⟨z, rfl, _⟩ := Scheme.exists_preimage_of_isPullback hs y t hy
    change π (i z) = x at hxy
    rw [← Scheme.Hom.comp_apply, he] at hxy
    apply hn
    refine D.mem_smoothLocus_of_isPullback_of_mem_smoothLocus _
      D.flat_universalFamilyMapOver_nonzeroFibreOpen a ha i _ hs z ?_
    refine mem_smoothLocus_zeroScheme_of_jet D.toBase D.L (D.sectionOf v) z ?_
    change (D.L.presheaf.Γgerm ((D.divisor v).subschemeι z)).hom (D.sectionOf v) ∉
      maximalSqSmul D.L ((D.divisor v).subschemeι z)
    rwa [hxy]
  by_contra hn
  exact hy.2 ⟨y, ⟨e, hn⟩, rfl⟩

end Stacks.Bertini.FamilyDivisors
