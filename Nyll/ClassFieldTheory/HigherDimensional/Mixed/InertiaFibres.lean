/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedDatum
public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaBound
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Uniform inertia bounds on the vertical test curves of a family -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral

variable {X S V T : Scheme.{u}} {D : SplittingRule X} {B n : ℕ}

/-- On all smooth curves mapping to a fibre, including those mapped to a
single point, bound the order of the quotient and the exponent of inertia
on a smooth proper completion. -/
def InertiaFibres (D : SplittingRule X) (f : X ⟶ S) (B n : ℕ) : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] {Y C : Scheme.{u}}
    (q : C ⟶ Spec (.of k)) [IsCurve k q] [SmoothOfRelativeDimension 1 q] [IsProper q]
    (l : Y ⟶ C) [IsOpenImmersion l] [IsCurve k (l ≫ q)] [SmoothOfRelativeDimension 1 (l ≫ q)]
    (i : Y ⟶ X) [LocallyOfFiniteType i], (Set.range (i ≫ f)).Subsingleton →
      (D.pull i).InertiaBound l B n

/-- Inertia bounds survive arbitrary changes of the base and total space. -/
theorem InertiaFibres.pull {f : X ⟶ S} (h : InertiaFibres D f B n)
    (a : V ⟶ X) [LocallyOfFiniteType a] (g : V ⟶ T) (b : T ⟶ S)
    (he : ∀ x, f (a x) = b (g x)) : InertiaFibres (D.pull a) g B n := by
  intro k _ _ Y C q _ _ _ l _ _ _ i _ hs
  rw [SplittingRule.pull_comp]
  apply h q
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hx : g (i x) = g (i y) := hs (Set.mem_range_self x) (Set.mem_range_self y)
  exact (he (i x)).trans ((congrArg b hx).trans (he (i y)).symm)

variable {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p]

/-- The order bound alone gives a uniform exponent, useful on the
arithmetic base where finitely many characteristics may be removed. -/
theorem BoundedDatum.inertiaFibres_factorial (h : BoundedDatum p D B) (f : X ⟶ S) :
    InertiaFibres D f B B.factorial := by
  intro E _ _ Y C q _ _ _ l _ _ _ i _ _
  let c := l ≫ q
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal Y
  have hi : i ≫ p = c ≫ specULiftZIsTerminal.from _ := specULiftZIsTerminal.hom_ext _ _
  have : IsSeparated (i ≫ p) := by rw [hi]; infer_instance
  have : QuasiCompact c := (inferInstance : IsCurve E (l ≫ q)).toIsVariety.toQuasiCompact
  have : QuasiCompact (specULiftZIsTerminal.from (Spec (.of E))) :=
    ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have : QuasiCompact (i ≫ p) := by rw [hi]; infer_instance
  have : QuasiCompact i := QuasiCompact.of_comp i p
  let m := (exists_curveModel (i ≫ p) (IsCurve.topologicalKrullDim_eq_one (f := c))).some
  let z := Y.genericExtensionMorphism (SeparableClosure Y.functionField)
  obtain ⟨N, hN, hB⟩ := h.bounded_test m i z
  refine ⟨N, hN, hB, ?_⟩
  intro x σ _
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨b, hb⟩ := Nat.dvd_factorial Subgroup.index_pos hB
  rw [hb, pow_mul]
  exact N.toSubgroup.pow_mem (N.toSubgroup.pow_index_mem _) b

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
