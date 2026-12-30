/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Interpolation
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.BoundaryExtension
import Nyll.SchemeTheory.Divisors.PrincipalNeighbourhood

/-! # Extending interpolation from an arbitrary dense open of an affine variety -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)
    [IsIntegral Y] [IsAffine Y] (i : Y ⟶ X) [LocallyOfFiniteType i]
    [Smooth (i ≫ p)] [IsSeparated (i ≫ p)]

include ht hφ in
/-- An interpolating character on a nonempty open of a smooth integral
affine test scheme extends over the entire test scheme. -/
theorem affine_interpolation_of_open (U : Y.Opens) [IsIntegral U.toScheme]
    (h : Interpolates p φ (U.ι ≫ i)) : Interpolates p φ i := by
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  let u : U.toScheme := Classical.arbitrary U.toScheme
  obtain ⟨D, hd, hle⟩ := Scheme.exists_cartier_complement_le U u
  let V := D.val.supportComplement
  have : Nonempty V.toScheme := ⟨⟨u.val, hd⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let z := V.toScheme.algClosedPointHom ⟨u.val, hd⟩
  have hv := h.restrict V.ι (by rw [Scheme.Opens.range_ι]; exact hle)
  obtain ⟨ψ, hc, he⟩ := hv _ z
  let f := mapClasses (i ≫ p) p i rfl
  have hf : Continuous f := continuous_mapClasses _ _ _ _
  have hψ : Matches (i ≫ p) (φ.comp f) V.ι ψ := by
    intro F _ _ a
    unfold f
    rw [he, AddMonoidHom.comp_apply, mapClasses_fieldClass,
      Category.assoc]
  obtain ⟨χ, hχ, heχ⟩ := exists_matches_of_boundary (i ≫ p) ht (φ.comp f) (hφ.comp hf) D z ψ hc hψ
  have he' : Matches p φ i χ := by
    intro F _ _ a
    rw [heχ, Category.comp_id, AddMonoidHom.comp_apply]
    exact congrArg φ (mapClasses_fieldClass (i ≫ p) p i rfl a)
  exact he'.interpolates hχ

end HigherDimensionalClassFieldTheory.Wiesend
