/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalTransfer
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalizedClosure
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ContractedCurve

/-! # A contracted arithmetic curve is vertical -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T X : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (f : T ⟶ X) [LocallyOfFiniteType f]

/-- Contracted curves contribute their relative degree at the closed
point. The horizontal case is ruled out by the image of the generic point. -/
theorem exists_contracted_transfer (hc : IsClosed ({f (genericPoint T)} : Set X)) :
    let := p.arithmetic_jacobson
    ∃ g : m.Group →+ Classes p, Continuous g ∧
      ∀ a, g (m.cycles a) = cycles p (ZeroCycle.push f a) := by
  intro jac
  have hb : specULiftZIsTerminal.from T (genericPoint T) = p (f (genericPoint T)) := by
    rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from T) (f ≫ p), Scheme.Hom.comp_apply]
  cases m with
  | horizontal K j =>
    exfalso
    apply horizontal_base K j
    rw [hb]
    have := Scheme.Hom.arithmetic_jacobson (𝟙 (Spec (.of (ULift.{u} ℤ))))
    exact p.closedPoints_subset_preimage_closedPoints hc
  | vertical v c =>
    let y := f (genericPoint T)
    let i := X.fromSpecResidueField y
    have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hc
    obtain ⟨φ, (hφ : φ ≫ i = f)⟩ := f.exists_factor_residue_of_closed_generic hc
    have : LocallyOfFiniteType (φ ≫ i) := by rw [hφ]; infer_instance
    have := locallyOfFiniteType_of_comp φ i
    have hv : (i ≫ p) (genericPoint _) = v.val := by
      refine (congrArg (⇑(i ≫ p)) (Subsingleton.elim
         (genericPoint _) (φ (genericPoint T)))).trans ?_
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, hφ, Scheme.Hom.comp_apply, ← hb]
      exact vertical_base v c _
    obtain ⟨d, _, _⟩ := vertical_structure_of_generic (i ≫ p) v hv
    obtain ⟨t, ht, _, he⟩ := Wiesend.exists_contracted_transfer c d φ (vertical_commutes v c d φ)
      Set.subsingleton_of_subsingleton
    refine ⟨(fromVertical v d p i).comp t, (continuous_fromVertical _ _ _ _).comp ht, ?_⟩
    intro a
    change fromVertical v d p i (t (curveCycles c a)) = _
    rw [he, fromVertical_cycles]
    have := LocallyOfFiniteType.jacobsonSpace d
    have hpush {u w : T ⟶ X} [LocallyOfFiniteType u] [LocallyOfFiniteType w]
        (hu : u = w) : ZeroCycle.push u = ZeroCycle.push w := by subst w; rfl
    rw [← hpush hφ, ZeroCycle.push_comp]
    rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
