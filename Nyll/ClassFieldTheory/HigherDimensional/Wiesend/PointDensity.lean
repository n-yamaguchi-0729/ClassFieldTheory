/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Artin
public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # Frobenius density on zero-cycles without properness -/

public section

universe u

open CategoryTheory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.ZeroCycle

variable {k E : Type u} [Field k] [Field E] [Finite E] {X : Scheme.{u}}

/-- A point over a finite field is finite on any separated scheme over
a field, even when the morphism is not specified as a point over the base. -/
theorem isFinite_fieldPoint (p : X ⟶ Spec (.of k)) [IsSeparated p] (x : Spec (.of E) ⟶ X) :
    IsFinite x := by
  let : Algebra k E := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap k E)) = x ≫ p :=
    Spec.map_preimage _
  have : IsFinite (x ≫ p) := he ▸ ZeroCycle.finite_specMap (k := k) E
  exact IsFinite.of_comp x p

end AlgebraicGeometry.ZeroCycle

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

omit [IsSeparated p] in
/-- Field-valued points carry the multiplicity of the residue extension. -/
theorem artin_fieldPoint {E : Type u} [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) [LocallyOfFiniteType x] :
    let := LocallyOfFiniteType.jacobsonSpace p
    artin p z (ZeroCycle.fieldPoint x) = Additive.ofMul (fieldPointFrobenius z x) := by
  intro jac
  let y := ξ E (SeparableClosure E)
  unfold ZeroCycle.fieldPoint
  apply Additive.toMul.injective
  rw [← artin_push (𝟙 _) y p z x, ZeroCycle.spectrumPoint, artin_point,
    closedPointFrobenius_spec]
  change abelianFundamentalGroupHom y x z (fieldPointFrobenius y (E := E) (𝟙 _)) =
    fieldPointFrobenius z x
  rw [fieldPointFrobenius_map, Category.id_comp]

/-- A finite-field-valued point has its Frobenius in the group generated
by the classes of the closed points, with the correct multiplicity. -/
theorem fieldPointFrobenius_mem_artin_range {E : Type u} [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) : Additive.ofMul (fieldPointFrobenius z x) ∈ (artin p z).range := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  exact ⟨ZeroCycle.fieldPoint x, artin_fieldPoint p z x⟩

/-- Nonabelian Chebotarev implies density of the Artin image already on
the discrete group of zero-cycles. -/
theorem artin_dense_of_fieldFrobenius (hd : Dense (fieldFrobeniusElements z)) :
    DenseRange (artin p z) := by
  have hr := (TopologicalAbelianization.surjective_mk π₁ᵉᵗ(z)).denseRange.dense_image
    QuotientGroup.continuous_mk hd
  change Dense (Set.range (fun a ↦ (artin p z a).toMul))
  apply Dense.mono _ hr
  rintro _ ⟨g, ⟨E, _, _, x, hx⟩, rfl⟩
  obtain ⟨a, ha⟩ := fieldPointFrobenius_mem_artin_range p z x
  exact ⟨a, (congrArg Additive.toMul ha).trans hx.abelian.symm⟩

end HigherDimensionalClassFieldTheory
