/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.OrderModel
public import Nyll.SchemeTheory.RingTheory.CurveCovers.ExtendedOrder
public import Nyll.EtaleFundamentalGroups.Normalization.AffineUnramifiedSubfield
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality

/-! # Unramified generic fields of a proper curve on the polynomial charts -/

public section

open CategoryTheory CategoryTheory.PreGaloisCategory Algebra.CurveCovers

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- A generic Galois element acting trivially before a morphism
also acts trivially after the morphism. -/
theorem fieldSourceKernel_le_of_extension (Ω : Type u) [Field Ω]
    [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
    (i : Spec (.of K) ⟶ Y) (j : Spec (.of K) ⟶ X)
    (f : Y ⟶ X) (h : i ≫ f = j) :
    (fieldSourceAbsoluteGaloisHom K Ω i).toMonoidHom.ker ≤
    (fieldSourceAbsoluteGaloisHom K Ω j).toMonoidHom.ker := by
  intro σ hσ
  have hpoint : (ξ K Ω ≫ i) ≫ f = ξ K Ω ≫ j := by rw [Category.assoc, h]
  have he := fieldSourceAbsoluteGaloisHom_naturality K K Ω f i j hpoint σ
  change fieldSourceAbsoluteGaloisHom K Ω i σ = 1 at hσ
  rw [hσ, map_one, map_one] at he
  exact he.symm

/-- A finite field cut out by the generic kernel of a proper model extends
étale to every normal order. This works in arbitrary characteristic. -/
theorem extendedOrder_of_proper [Algebra k Ω] [IsScalarTower k K Ω]
    (p : X ⟶ Spec (.of k)) [IsProperVariety k p]
    (j : Spec (.of K) ⟶ X) (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (hE : (fieldSourceAbsoluteGaloisHom K Ω j).toMonoidHom.ker ≤ E.fixingSubgroup)
    (O : LineOrder k K) : Nonempty (ExtendedOrder O E) := by
  obtain ⟨f, hf⟩ := extend_from_lineOrder O p j hj
  let : Algebra O.A Ω := ((algebraMap K Ω).comp (algebraMap O.A K)).toAlgebra
  have : IsScalarTower O.A K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale O.A (integralClosure O.A E) :=
    (EtaleFundamentalGroups.integralClosure_etale_iff_fieldSourceKernel_le_fixingSubgroup
      O.A K Ω E).mpr ((fieldSourceKernel_le_of_extension Ω _ j f hf).trans hE)
  exact extended_order_of_etale O E

end AlgebraicGeometry.FiniteEtale
