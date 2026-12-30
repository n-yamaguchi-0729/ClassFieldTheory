/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MovingCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterDescent
public import Mathlib.RingTheory.Coprime.Lemmas
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Moving Wiesend classes into a fixed dense open in discrete torsion quotients -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T]

theorem fieldClass_extension (x : Spec (.of E) ⟶ X)
    (F : Type u) [Field F] [Finite F] [Algebra E F] :
    fieldClass p (Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫ x) =
      Module.finrank E F • fieldClass p x := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.finite_specMap (k := E) F
  have := ZeroCycle.isFinite_fieldPoint p x
  simp only [fieldClass]
  rw [ZeroCycle.fieldPoint_comp, ZeroCycle.fieldPoint,
    ZeroCycle.push_spectrumPoint, map_nsmul, map_nsmul]
  rfl

theorem mem_of_coprime_nsmul (H : AddSubgroup T) {t : T} {m n : ℕ}
    (hm : m • t = 0) (hc : Nat.Coprime n m) (h : n • t ∈ H) : t ∈ H := by
  obtain ⟨a, b, he⟩ := hc.isCoprime
  have h' : (a * n + b * m : ℤ) • t ∈ H := by
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hm, smul_zero, add_zero]
    exact H.zsmul_mem h a
  rwa [he, one_smul] at h'

variable [IsIntegral X] [Smooth p] [QuasiCompact p] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

omit [IsIntegral X] [Smooth p] in
include ht hφ in
/-- In a discrete torsion quotient a point of a normalized curve can be
replaced by a single finite-field-valued point in any nonempty open of it. -/
theorem exists_fieldClass_on_curve_open (C : ClosedCurve p) (V : C.normalized.Opens)
    (hv : (V : Set C.normalized).Nonempty) (y : Spec (.of E) ⟶ C.normalized) :
    ∃ (F : Type u) (_ : Field F) (_ : Finite F) (a : Spec (.of F) ⟶ V.toScheme),
      φ (fieldClass p ((a ≫ V.ι) ≫ C.inclusion)) = φ (fieldClass p (y ≫ C.inclusion)) := by
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  have : Nonempty V.toScheme := hv.to_subtype
  have := isIntegral_of_isOpenImmersion V.ι
  have := LocallyOfFiniteType.isLocallyNoetherian C.base
  have := Smooth.isNormalIntegral_of_isIntegral C.base
  let w := V.toScheme.genericExtensionMorphism (AlgebraicClosure V.toScheme.functionField)
  let z := w ≫ V.ι
  obtain ⟨χ, hχ⟩ := exists_testCharacter p ht φ hφ C.inclusion z
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z y
  have hd := (fundamentalGroupHom_surjective_of_isOpenImmersion V.ι w).denseRange.dense_image
    (fundamentalGroupHom V.ι w).continuous (dense_fieldFrobeniusElements_smooth (V.ι ≫ C.base) w)
  obtain ⟨_, ⟨b, ⟨F, _, _, a, hb⟩, rfl⟩, he⟩ := hd.exists_mem_open
    ((isOpen_discrete {χ g}).preimage χ.continuous) ⟨g, rfl⟩
  refine ⟨F, inferInstance, inferInstance, a, Multiplicative.ofAdd.injective ?_⟩
  rw [← hχ _ _ (hb.map V.ι), ← hχ _ _ hg]
  exact he

include ht hφ in
/-- Generation from any nonempty open, as a criterion for subgroup
membership. The target need only be torsion, with no common exponent. -/
theorem range_le_of_open_points (hd : 0 < topologicalKrullDim X)
    (U : X.Opens) (hu : (U : Set X).Nonempty) (H : AddSubgroup T)
    (hH : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
      Set.range x ⊆ U → φ (fieldClass p x) ∈ H) : φ.range ≤ H := by
  have : DiscreteTopology (T ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  let ψ := QuotientAddGroup.mk' H
  have hψ : Continuous ψ := continuous_of_discreteTopology
  have he : ψ.comp φ = 0 := by
    refine continuous_hom_ext p (hψ.comp hφ) continuous_const ?_
    intro x
    have := p.finite_residueField_of_closed x
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply]
    let a : Spec (.of (X.residueField x.val)) ⟶ X := X.fromSpecResidueField x.val
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    obtain ⟨m, hm, ht'⟩ := (ht (φ (fieldClass p a))).exists_nsmul_eq_zero
    obtain ⟨C, F, _, _, _, y, hv, hy, hc⟩ := exists_incident_meeting p hd U hu a m hm
    obtain ⟨L, _, _, b, hb⟩ := exists_fieldClass_on_curve_open p ht φ hφ C
      (C.inclusion ⁻¹ᵁ U) hv y
    apply mem_of_coprime_nsmul H ht' hc
    rw [← map_nsmul, ← fieldClass_extension p a F, ← hy, ← hb]
    apply hH
    rintro _ ⟨s, rfl⟩
    exact (b s).property
  rintro _ ⟨a, rfl⟩
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he a)

end HigherDimensionalClassFieldTheory.Wiesend
