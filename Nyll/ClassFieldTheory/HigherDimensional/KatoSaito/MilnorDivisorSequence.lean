/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RationalSections

/-! # The relative Milnor divisor sequence

We use the unit symbol to put the relative Milnor sheaf itself on the
left of the rational divisor sequence. Its connecting morphism is the
one used in the comparison with classical idèles.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    (I : X.IdealSheafData)

/-- The first Milnor symbol evaluated at the generic fibre. -/
abbrev milnorToRational : relativeMilnor I 1 ⟶ rationalUnits p :=
  (congruenceIso I).hom ≫ congruenceToRational p I

/-- The divisor sequence with the original Milnor coefficients. -/
abbrev milnorDivisorComplex :=
  ShortComplex.mk (milnorToRational p I) (principal p I)
    (by rw [milnorToRational, Category.assoc, principal, cokernel.condition, comp_zero])

/-- The comparison changes coefficients only in the kernel. -/
def milnorDivisorIso : milnorDivisorComplex p I ≅ divisorComplex p I :=
  ShortComplex.isoMk (congruenceIso I) (Iso.refl _) (Iso.refl _)
    (Category.comp_id _).symm ((Category.id_comp _).trans (Category.comp_id _).symm)

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]

theorem milnorDivisor_shortExact : (milnorDivisorComplex p I).ShortExact :=
  ShortComplex.shortExact_of_iso (milnorDivisorIso p I).symm (divisorComplex_shortExact p I)

theorem milnorDivisor_sectionBoundary (D : globalDivisors p I) :
    Sheaf.H.sectionBoundary (baseObject_isTerminal X) (milnorDivisor_shortExact p I) D =
      divisorBoundary p I D := by
  apply (congruenceEquiv I).injective
  rw [divisorBoundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact (Sheaf.H.sectionBoundary_naturality (baseObject_isTerminal X)
    (milnorDivisor_shortExact p I) (divisorComplex_shortExact p I)
    (milnorDivisorIso p I).hom D).symm

theorem exists_milnorToRational (V : X.Etale) (s : (rationalUnits p).obj.obj (op V))
    (h : (principal p I).hom.app (op V) s = 0) :
    ∃ c, (milnorToRational p I).hom.app (op V) c = s := by
  have := mono_congruenceToRational p I
  obtain ⟨b, hb⟩ := (Sheaf.cokernel_sections_eq_zero_iff (congruenceToRational p I) V s).mp h
  refine ⟨(congruenceIso I).inv.hom.app (op V) b, ?_⟩
  have he : (congruenceIso I).inv ≫ milnorToRational p I = congruenceToRational p I :=
    (congruenceIso I).inv_hom_id_assoc _
  exact (congrArg (fun r : congruenceUnits I ⟶ rationalUnits p =>
    r.hom.app (op V) b) he).trans hb

end HigherDimensionalClassFieldTheory.KatoSaito
