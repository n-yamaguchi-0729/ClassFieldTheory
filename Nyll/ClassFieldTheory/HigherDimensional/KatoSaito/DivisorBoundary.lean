/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorSheaf
public import Nyll.SchemeTheory.Nisnevich.FieldDirectImage

/-! # The dimension-one Kato–Saito group via divisors with modulus

The quotient of divisor sections by global principal divisors maps
isomorphically to the first Nisnevich cohomology of congruence units.
The isomorphism is induced by the actual connecting homomorphism. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

/-- The base scheme considered as an object of its small site. -/
abbrev baseObject (X : Scheme.{u}) := Scheme.Etale.mk (𝟙 X)

/-- Terminality of the base object. -/
def baseObject_isTerminal (X : Scheme.{u}) : IsTerminal (baseObject X) :=
  MorphismProperty.Over.mkIdTerminal (show MorphismProperty Scheme.{u} from @Etale) X

variable {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)

/-- The global sections of the divisor sheaf. -/
abbrev globalDivisors (I : X.IdealSheafData) :=
  (divisorSheaf p I).obj.obj (op (baseObject X))

/-- The map on global sections from rational functions to divisors. -/
abbrev globalPrincipal (I : X.IdealSheafData) :=
  (principal p I).hom.app (op (baseObject X))

/-- The quotient by global principal divisors. -/
abbrev divisorClasses (I : X.IdealSheafData) :=
  globalDivisors p I ⧸ (globalPrincipal p I).hom.range

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]

/-- The connecting homomorphism from divisors to the Kato–Saito group. -/
def divisorBoundary (I : X.IdealSheafData) : globalDivisors p I →+ Classes I 1 :=
  (congruenceEquiv I).symm.toAddMonoidHom.comp
    (Sheaf.H.sectionBoundary (baseObject_isTerminal X) (divisorComplex_shortExact p I))

theorem divisorBoundary_eq_zero_iff (I : X.IdealSheafData) (D : globalDivisors p I) :
    divisorBoundary p I D = 0 ↔ ∃ x, globalPrincipal p I x = D := by
  rw [← (congruenceEquiv I).injective.eq_iff, map_zero, divisorBoundary,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  exact Sheaf.H.sectionBoundary_eq_zero_iff _ _ _

theorem divisorBoundary_surjective (I : X.IdealSheafData) :
    Function.Surjective (divisorBoundary p I) :=
  (congruenceEquiv I).symm.surjective.comp
    (Sheaf.H.sectionBoundary_surjective (baseObject_isTerminal X)
      (divisorComplex_shortExact p I) (field_directImage_h1_eq_zero p _))

/-- Comparison of the quotient of divisor sections with the genuine
Nisnevich cohomology group. -/
def divisorClassesEquiv (I : X.IdealSheafData) : divisorClasses p I ≃+ Classes I 1 :=
  (Sheaf.H.sectionQuotientEquiv (baseObject_isTerminal X) (divisorComplex_shortExact p I)
    (field_directImage_h1_eq_zero p _)).trans (congruenceEquiv I).symm

theorem divisorClassesEquiv_mk (I : X.IdealSheafData) (D : globalDivisors p I) :
    divisorClassesEquiv p I (QuotientAddGroup.mk D) = divisorBoundary p I D := rfl

theorem transition_divisorBoundary (h : I ≤ J) (D : globalDivisors p I) :
    transition h 1 (divisorBoundary p I D) =
      divisorBoundary p J ((relaxDivisors p h).hom.app (op (baseObject X)) D) := by
  apply (congruenceEquiv J).injective
  rw [congruenceEquiv_transition, divisorBoundary, divisorBoundary,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact (Sheaf.H.sectionBoundary_naturality (baseObject_isTerminal X)
    (divisorComplex_shortExact p I) (divisorComplex_shortExact p J)
    (relaxComplex p h) D).symm

end HigherDimensionalClassFieldTheory.KatoSaito
