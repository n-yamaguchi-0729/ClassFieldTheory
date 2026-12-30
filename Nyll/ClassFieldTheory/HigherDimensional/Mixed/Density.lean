/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Classes

/-! # Density of zero cycles including in archimedean directions -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The images of the closed points generate a dense subgroup, without
any assumption on the dimension or on smoothness of the ambient scheme. -/
theorem cycles_dense : DenseRange (cycles p) := by
  let S := (cycles p).range.topologicalClosure
  let q := QuotientAddGroup.mk' S
  have hd (d : ZeroCycle X) : q (cycles p d) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      ((cycles p).range.le_topologicalClosure ⟨d, rfl⟩)
  have he : q = 0 := by
    apply hom_ext p hd
    intro C a
    have hc : IsClosed (fromCurve p C ⁻¹' (S : Set (Classes p))) :=
      (AddSubgroup.isClosed_topologicalClosure _).preimage (continuous_fromCurve p C)
    have h : Set.range (C.model.cycles) ⊆ fromCurve p C ⁻¹' (S : Set (Classes p)) := by
      rintro _ ⟨d, rfl⟩
      have := p.arithmetic_jacobson
      exact (cycles p).range.le_topologicalClosure
        ⟨ZeroCycle.push C.inclusion d, (fromCurve_cycles p C d).symm⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (closure_minimal h hc (C.model.cycles_dense a))
  intro x
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he x)

/-- A continuous homomorphism to a Hausdorff group is determined by the
values at the original closed points. -/
theorem continuous_hom_ext {B : Type*} [AddCommGroup B] [TopologicalSpace B] [T2Space B]
    {φ ψ : Classes p →+ B} (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ x, φ (cycles p (ZeroCycle.point x)) = ψ (cycles p (ZeroCycle.point x))) :
    φ = ψ := by
  have h : φ.comp (cycles p) = ψ.comp (cycles p) := ZeroCycle.hom_ext he
  exact DFunLike.coe_injective ((cycles_dense p).equalizer hφ hψ (congrArg DFunLike.coe h))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
