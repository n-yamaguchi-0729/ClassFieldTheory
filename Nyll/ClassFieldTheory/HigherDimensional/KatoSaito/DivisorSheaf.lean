/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CongruenceSections
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # The divisor sheaf with modulus

Given a schematically dominant map `p`, take the quotient of the direct
image of units by regular units congruent to one. For a generic point
these are the local Cartier divisor classes with the additional data at
the modulus. The quotient is formed in Nisnevich sheaves. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {Y : Scheme.{u}}

variable (p : Y ⟶ X)

/-- Units on the inverse images of test objects. -/
abbrev rationalUnits := (directImage p).obj (unitSheaf Y)

/-- Restriction of regular units satisfying the modulus. -/
def congruenceToRational (I : X.IdealSheafData) : congruenceUnits I ⟶ rationalUnits p :=
  congruenceInclusion I ≫ restrictUnits p

theorem relax_congruenceToRational (h : I ≤ J) :
    relax unitsCoefficients h ≫ congruenceToRational p J = congruenceToRational p I := by
  unfold congruenceToRational
  rw [← Category.assoc, relax_congruenceInclusion]

/-- The quotient sheaf of divisors with modulus, relative to `p`. -/
abbrev divisorSheaf (I : X.IdealSheafData) := cokernel (congruenceToRational p I)

/-- The local divisor map with modulus. -/
abbrev principal (I : X.IdealSheafData) : rationalUnits p ⟶ divisorSheaf p I :=
  cokernel.π (congruenceToRational p I)

/-- Forget some of the congruence conditions on a divisor. -/
def relaxDivisors (h : I ≤ J) : divisorSheaf p I ⟶ divisorSheaf p J :=
  cokernel.desc _ (principal p J) (by
    rw [← relax_congruenceToRational p h, Category.assoc, principal, cokernel.condition,
      comp_zero])

theorem principal_relaxDivisors (h : I ≤ J) :
    principal p I ≫ relaxDivisors p h = principal p J :=
  cokernel.π_desc _ _ _

theorem relaxDivisors_id (I : X.IdealSheafData) :
    relaxDivisors p (le_refl I) = 𝟙 (divisorSheaf p I) := by
  rw [← cancel_epi (principal p I), principal_relaxDivisors, Category.comp_id]

theorem relaxDivisors_comp (h : I ≤ J) (g : J ≤ L) :
    relaxDivisors p (h.trans g) = relaxDivisors p h ≫ relaxDivisors p g := by
  rw [← cancel_epi (principal p I), principal_relaxDivisors, ← Category.assoc,
    principal_relaxDivisors, principal_relaxDivisors]

/-- The complex of the regular and rational units and their quotient. -/
abbrev divisorComplex (I : X.IdealSheafData) :=
  ShortComplex.mk (congruenceToRational p I) (principal p I) (cokernel.condition _)

/-- Relaxation of the modulus on the divisor sequence. -/
def relaxComplex (h : I ≤ J) : divisorComplex p I ⟶ divisorComplex p J :=
  { τ₁ := relax unitsCoefficients h
    τ₂ := 𝟙 _
    τ₃ := relaxDivisors p h
    comm₁₂ := (relax_congruenceToRational p h).trans (Category.comp_id _).symm
    comm₂₃ := (Category.id_comp _).trans (principal_relaxDivisors p h).symm }

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]

theorem mono_congruenceToRational (I : X.IdealSheafData) : Mono (congruenceToRational p I) := by
  have := mono_congruenceInclusion I
  have := mono_restrictUnits p
  unfold congruenceToRational
  infer_instance

theorem divisorComplex_shortExact (I : X.IdealSheafData) :
    (divisorComplex p I).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := mono_congruenceToRational p I
  epi_g := inferInstanceAs (Epi (principal p I))

/-- A principal divisor vanishes on a test object exactly when it comes
from a regular unit satisfying the congruence on this very object. -/
theorem principal_eq_zero_iff (I : X.IdealSheafData) (V : X.Etale)
    (s : (rationalUnits p).obj.obj (op V)) :
    (principal p I).hom.app (op V) s = 0 ↔
      ∃ t, (restrictUnits p).hom.app (op V) t = s ∧
        (restrictUnits I.subschemeι).hom.app (op V) t = 0 := by
  have := mono_congruenceToRational p I
  rw [principal, Sheaf.cokernel_sections_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(congruenceInclusion I).hom.app (op V) y, hy,
      (restrictUnits_eq_zero_iff I V _).mpr ⟨y, rfl⟩⟩
  · rintro ⟨t, he, ht⟩
    obtain ⟨y, hy⟩ := (restrictUnits_eq_zero_iff I V t).mp ht
    exact ⟨y, (congrArg ((restrictUnits p).hom.app (op V)) hy).trans he⟩

end HigherDimensionalClassFieldTheory.KatoSaito
