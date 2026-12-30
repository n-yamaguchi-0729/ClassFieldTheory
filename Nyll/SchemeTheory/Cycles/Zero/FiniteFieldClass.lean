/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue

/-! # Chow classes of finite-field-valued points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k E : Type u} [Field k] [Field E] [Finite E]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (x : Spec (.of E) ⟶ X)

include p in
/-- A point with values in a finite field is finite over a proper scheme. -/
theorem isFinite_fieldPoint : IsFinite x := by
  let : Algebra k E := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap k E)) = x ≫ p :=
    Spec.map_preimage _
  have : IsFinite (x ≫ p) := he ▸ ZeroCycle.finite_specMap (k := k) E
  exact IsFinite.of_comp x p

/-- The class with multiplicity given by the residue field extension.
No common choice of ground field for the point and the target is required. -/
def fieldPoint : ChowZero p :=
  let := LocallyOfFiniteType.jacobsonSpace p
  let := isFinite_fieldPoint p x
  classOf p (ZeroCycle.fieldPoint x)

/-- Over the residue field the multiplicity equals one. -/
theorem fieldPoint_fromSpecResidueField [Finite k] (a : closedPoints X) :
    let := p.finite_residueField_of_closed a
    fieldPoint p (E := X.residueField a.val) (X.fromSpecResidueField a.val) =
      classOf p (ZeroCycle.point a) := by
  intro fin
  have := LocallyOfFiniteType.jacobsonSpace p
  exact congrArg (classOf p) (ZeroCycle.fieldPoint_fromSpecResidueField a)

/-- Extension of the field of definition multiplies the class by its degree. -/
theorem fieldPoint_extension (F : Type u) [Field F] [Finite F] [Algebra E F] :
    fieldPoint p (Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫ x) =
      Module.finrank E F • fieldPoint p x := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.finite_specMap (k := E) F
  have := isFinite_fieldPoint p x
  simp only [fieldPoint]
  rw [ZeroCycle.fieldPoint_comp, ZeroCycle.fieldPoint,
    ZeroCycle.push_spectrumPoint, map_nsmul, map_nsmul]
  rfl

/-- A rational point has Chow degree one. -/
theorem degree_fieldPoint [Finite k] (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) :
    degree p (fieldPoint p a) = 1 := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := isFinite_fieldPoint p a
  rw [fieldPoint, degree_classOf, ZeroCycle.degree_fieldPoint a p ha]

/-- Finite-field-valued points suffice to test equality of two homomorphisms. -/
theorem hom_ext_fieldPoint [Finite k] {A : Type*} [AddCommGroup A]
    {ψ φ : ChowZero p →+ A}
    (h : ∀ (L : Type u) [Field L] [Finite L] (y : Spec (.of L) ⟶ X),
      ψ (fieldPoint p y) = φ (fieldPoint p y)) : ψ = φ := by
  apply hom_ext p
  intro a
  have := p.finite_residueField_of_closed a
  rw [← fieldPoint_fromSpecResidueField]
  exact h _ _

end AlgebraicGeometry.ChowZero
