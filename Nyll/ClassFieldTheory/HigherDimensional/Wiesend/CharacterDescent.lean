/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.InertCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenDetection
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CoveringData
public import Nyll.EtaleFundamentalGroups.CoveringData.LabelDescent

/-! # From effective covering data to continuous characters -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

/-- In positive dimension every effective system of discrete abelian
labels, effective also for quotients on its curves, comes from a unique
continuous global character. No uniform exponent needs to be chosen. -/
theorem existsUnique_of_effective {T : Type v} [CommGroup T] [TopologicalSpace T]
    [DiscreteTopology T] (hd : 0 < topologicalKrullDim X) (χ : CoveringDatum.Characters p T)
    (h : χ.EffectiveQuotients z) : ∃! ψ : B →ₜ* T, χ.Realizes ψ := by
  obtain ⟨N, hn⟩ := h χ (by intros; exact le_rfl)
  obtain ⟨C, hc⟩ := exists_inert_normalized p (quotientProj N) hd (quotientProj_surjective N)
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  have hden := dense_fieldFrobeniusElements_smooth p z
  obtain ⟨ψ, he⟩ := χ.exists_of_inert hn C.inclusion w s (hc w s) hden h
  refine ⟨ψ, he, ?_⟩
  intro φ hφ
  apply TopologicalAbelianization.hom_ext
  have hf : (φ.comp (TopologicalAbelianization.mkₜ _)) =
      (ψ.comp (TopologicalAbelianization.mkₜ _)) := by
    apply DFunLike.coe_injective
    exact Continuous.ext_on hden (ContinuousMapClass.map_continuous _)
      (ContinuousMapClass.map_continuous _) (by
        rintro a ⟨F, _, _, x, ha⟩
        change φ (TopologicalAbelianization.mk _ a) = ψ (TopologicalAbelianization.mk _ a)
        rw [ha.abelian, hφ x, he x])
  intro g
  exact DFunLike.congr_fun hf g

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

/-- The character obtained from the covering data recovers the given
quotient map on the entire group, including the local factors at infinity. -/
theorem existsUnique_character_of_effective (hd : 0 < topologicalKrullDim X)
    (h : (characterData p ht φ hφ).EffectiveQuotients z) :
    ∃! ψ : Additive B →+ T, Continuous ψ ∧ ψ.comp ρ = φ := by
  obtain ⟨ψ, he, _⟩ := existsUnique_of_effective p z hd (characterData p ht φ hφ) h
  let u := ψ.toMonoidHom.toAdditiveLeft
  have hu : Continuous u := ψ.continuous
  have hf : u.comp ρ = φ := by
    refine continuous_hom_ext p (hu.comp (continuous_reciprocity p z)) hφ ?_
    intro x
    have := p.finite_residueField_of_closed x
    let t : Spec (.of (X.residueField x.val)) ⟶ X := X.fromSpecResidueField x.val
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply, reciprocity_fieldClass]
    exact congrArg Multiplicative.toAdd (show ψ (fieldPointFrobenius z t) =
      Multiplicative.ofAdd (φ (fieldClass p t)) from
        (he t).trans (characterData_point p ht φ hφ t))
  refine ⟨u, ⟨hu, hf⟩, ?_⟩
  rintro v ⟨hv, hvφ⟩
  exact DFunLike.coe_injective ((dense_reciprocity p z).equalizer hv hu
    (congrArg DFunLike.coe (hvφ.trans hf.symm)))

end HigherDimensionalClassFieldTheory.Wiesend
