/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Interpolation
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundaryExtension
import Nyll.SchemeTheory.Divisors.PrincipalNeighbourhood

/-! # Extending interpolation from an arbitrary dense open of an affine arithmetic scheme -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p]
    [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)
    [IsIntegral Y] [IsAffine Y] (i : Y ⟶ X) [LocallyOfFiniteType i]
    [IsDominant (i ≫ p)] [IsSeparated (i ≫ p)]

include hφ in
/-- An interpolating character on a nonempty open of a regular integral
affine test scheme extends over the entire test scheme. -/
theorem affine_interpolation_of_open (hY : IsRegular Y) (U : Y.Opens) [IsIntegral U.toScheme]
    (h : Interpolates p φ (U.ι ≫ i)) : Interpolates p φ i := by
  have := (i ≫ p).arithmetic_locallyNoetherian
  let u : U.toScheme := Classical.arbitrary U.toScheme
  obtain ⟨D, hd, hle⟩ := Scheme.exists_cartier_complement_le U u
  let V := D.val.supportComplement
  have : Nonempty V.toScheme := ⟨⟨u.val, hd⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let z := V.toScheme.algClosedPointHom ⟨u.val, hd⟩
  have hv := h.restrict V.ι (by rw [Scheme.Opens.range_ι]; exact hle)
  obtain ⟨ψ, hc, he⟩ := hv _ z
  let f := mapClasses (i ≫ p) p i
  have hf : Continuous f := continuous_mapClasses _ _ _
  have hψ : Matches (i ≫ p) (φ.comp f) V.ι ψ := by
    intro F _ _ a
    unfold f
    rw [he, AddMonoidHom.comp_apply, mapClasses_fieldClass,
      Category.assoc]
  obtain ⟨χ, hχ, heχ⟩ := exists_matches_of_boundary (i ≫ p) hY (φ.comp f)
    (hφ.comp hf) D z ψ hc hψ
  have he' : Matches p φ i χ := by
    intro F _ _ a
    rw [heχ, Category.comp_id, AddMonoidHom.comp_apply]
    exact congrArg φ (mapClasses_fieldClass (i ≫ p) p i a)
  exact he'.interpolates hχ

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
