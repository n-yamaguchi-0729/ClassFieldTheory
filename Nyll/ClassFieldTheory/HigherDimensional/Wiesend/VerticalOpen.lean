/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeVertical
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeTest
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MapReciprocity
import Nyll.SchemeTheory.Morphisms.ArithmeticCurveModel

/-! # Open curve tests inside a family proper over a curve -/

public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X D R A : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (f : D ⟶ R) [IsProper f]

/-- For a proper family, every vertical curve has proper normalization.
No smoothness or irreducibility of the total space is needed. -/
theorem verticalUnits_of_proper {T : Type v} [AddCommGroup T]
    [TopologicalSpace T] [DiscreteTopology T] (θ : Classes (f ≫ d) →+ T)
    (hc : Continuous θ) : VerticalUnits (f ≫ d) θ f := by
  have := LocallyOfFiniteType.jacobsonSpace d
  apply verticalUnits_of_normalizations (f ≫ d) θ hc f
  intro C hv
  let b := C.inclusion ≫ f
  let y := b (genericPoint C.normalized)
  have he : Set.range b = {y} := hv.eq_singleton_of_mem (Set.mem_range_self _)
  have hy : IsClosed ({y} : Set R) := he ▸ b.isClosedMap.isClosed_range
  let i := R.fromSpecResidueField y
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hy
  obtain ⟨a, ha⟩ := b.exists_factor_residue_of_closed_generic hy
  have : IsProper (a ≫ i) := by rw [show a ≫ i = b from ha]; infer_instance
  have := IsProper.of_comp a i
  have : Finite (R.residueField y) := d.finite_residueField_of_closed ⟨y, hy⟩
  have : IsFinite (i ≫ d) :=
    ZeroCycle.isFinite_fieldPoint (E := R.residueField y) (𝟙 _) (i ≫ d)
  have : IsProper C.base := by
    have ht : a ≫ i ≫ d = C.base := by
      rw [← Category.assoc, show a ≫ i = C.inclusion ≫ f from ha, Category.assoc, C.inclusion_base]
    rw [← ht]
    infer_instance
  rw [curveUnits_eq_bot_of_proper]
  exact bot_le

variable [IsIntegral X] [IsIntegral A] (z : Spec (.of Ω) ⟶ X) (j : D ⟶ X)
    [LocallyOfFiniteType j] (hj : j ≫ p = f ≫ d)
    (i : A ⟶ D) [LocallyOfFiniteType i] [QuasiCompact i] [IsSeparated i]
    (a : Spec (.of L) ⟶ A)

include hj in
/-- After restriction to a smooth open, the full abelian image of the
target satisfies the vertical boundary condition of the relative theorem. -/
theorem verticalTarget_of_proper :
    VerticalTarget (i ≫ f ≫ d) a (i ≫ f) (abelianFundamentalGroupHom a (i ≫ j) z) := by
  intro χ _ hc
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ d)
  let θ := χ.comp (reciprocity p z)
  have hθ : Continuous θ := hc.comp (continuous_reciprocity p z)
  let ψ := θ.comp (mapClasses (f ≫ d) p j hj)
  have hψ : Continuous ψ := hθ.comp (continuous_mapClasses _ _ _ _)
  let F := abelianFundamentalGroupHom a (i ≫ j) z
  let r := i ≫ f ≫ d
  have ht : (i ≫ j) ≫ p = r := by rw [Category.assoc, hj]
  have eq : (χ.comp F.toMonoidHom.toAdditive).comp (reciprocity r a) =
      ψ.comp (mapClasses r (f ≫ d) i rfl) := by
    apply DFunLike.coe_injective
    apply (cycles_dense r).equalizer
      ((hc.comp F.continuous).comp (continuous_reciprocity r a))
      (hψ.comp (continuous_mapClasses r (f ≫ d) i rfl))
    funext c
    have he := congrArg (fun b => χ (Additive.ofMul b))
      (reciprocity_mapClasses r p (i ≫ j) ht a z (cycles r c))
    simp only [Function.comp_apply, AddMonoidHom.comp_apply, ψ, θ, mapClasses_cycles,
      ZeroCycle.push_comp] at he ⊢
    exact he
  rw [eq]
  intro C c
  exact VerticalUnits.comp (f ≫ d) ψ hψ r i rfl (verticalUnits_of_proper d f ψ hψ)
    (i ≫ f) (𝟙 _) (Category.comp_id _).symm c

end HigherDimensionalClassFieldTheory.Wiesend
