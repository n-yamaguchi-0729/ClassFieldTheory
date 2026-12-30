/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchQuotient

/-! # Varying the local congruences in the branch presentation

Keep the relations coming from admissible elements of Milnor K₂ fixed.
The resulting quotient is functorial in the individual subgroups on all
interior branches. Any refinement of the induced principal-unit conditions
gives the same quotient. -/

@[expose] public section

noncomputable section

universe u

open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- Congruence subgroups on all interior branches. -/
abbrev BranchModuli := ∀ p : InteriorPrime J, AddSubgroup (Additive (Kappa p.val)ˣ)

/-- The local conditions directly induced by the surface modulus. -/
def branchModuli : BranchModuli J := fun p => branchPrincipal J p.val

variable (T : BranchModuli J)

/-- The direct sum of local quotients. -/
abbrev ReducedTerms :=
  ⨁ p : InteriorPrime J, Additive (Kappa p.val)ˣ ⧸ T p

/-- Componentwise reduction by the chosen subgroups. -/
def reduceWith : BranchTerms J →+ ReducedTerms J T :=
  DirectSum.map fun p : InteriorPrime J => QuotientAddGroup.mk' (T p)

theorem reduceWith_surjective : Function.Surjective (reduceWith J T) :=
  (DirectSum.map_surjective _).mpr (fun _ => QuotientAddGroup.mk'_surjective _)

/-- Relax the branch congruences. -/
def reduceProjection {T U : BranchModuli J} (h : T ≤ U) :
    ReducedTerms J T →+ ReducedTerms J U :=
  DirectSum.map fun p =>
    QuotientAddGroup.map (T p) (U p) (AddMonoidHom.id _) (fun _ hx => h p hx)

@[simp]
theorem reduceProjection_reduceWith {T U : BranchModuli J} (h : T ≤ U) (b : BranchTerms J) :
    reduceProjection J h (reduceWith J T b) = reduceWith J U b := by
  apply DFinsupp.ext
  intro p
  rfl

theorem reduceProjection_surjective {T U : BranchModuli J} (h : T ≤ U) :
    Function.Surjective (reduceProjection J h) := by
  intro b
  obtain ⟨a, rfl⟩ := reduceWith_surjective J U b
  exact ⟨_, reduceProjection_reduceWith J h a⟩

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- Reduce the terms and the admissible relations by the same local congruences. -/
abbrev ReducedClasses := ReducedTerms J T ⧸ (branchRelations J).map (reduceWith J T)

/-- Class of a family of local functions. -/
def reducedClass : BranchTerms J →+ ReducedClasses J T :=
  (QuotientAddGroup.mk' _).comp (reduceWith J T)

theorem reducedClass_surjective : Function.Surjective (reducedClass J T) :=
  (QuotientAddGroup.mk'_surjective _).comp (reduceWith_surjective J T)

theorem reducedClass_eq_zero_iff (b : BranchTerms J) :
    reducedClass J T b = 0 ↔
      ∃ c ∈ branchRelations J, reduceWith J T c = reduceWith J T b := by
  rw [reducedClass, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  rfl

/-- The sum of the induced homomorphisms on quotients, modulo admissible relations. -/
def classProjection {T U : BranchModuli J} (h : T ≤ U) :
    ReducedClasses J T →+ ReducedClasses J U :=
  QuotientAddGroup.map _ _ (reduceProjection J h) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, (reduceProjection_reduceWith J h b).symm⟩)

@[simp]
theorem classProjection_reducedClass {T U : BranchModuli J} (h : T ≤ U) (b : BranchTerms J) :
    classProjection J h (reducedClass J T b) = reducedClass J U b :=
  congrArg (QuotientAddGroup.mk' _) (reduceProjection_reduceWith J h b)

theorem classProjection_surjective {T U : BranchModuli J} (h : T ≤ U) :
    Function.Surjective (classProjection J h) := by
  intro b
  obtain ⟨a, rfl⟩ := reducedClass_surjective J U b
  exact ⟨_, classProjection_reducedClass J h a⟩

theorem classProjection_comp {T U V : BranchModuli J} (h : T ≤ U) (i : U ≤ V) :
    (classProjection J i).comp (classProjection J h) = classProjection J (h.trans i) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨b, rfl⟩ := reducedClass_surjective J T x
  rw [AddMonoidHom.comp_apply, classProjection_reducedClass, classProjection_reducedClass,
    classProjection_reducedClass]

end AlgebraicGeometry.RingMilnor.Surface
