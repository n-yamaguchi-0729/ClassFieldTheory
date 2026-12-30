/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ChowComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric

/-! # Kato–Saito and Wiesend over a finite field

Properness eliminates the whole boundary. The comparison works for
smooth proper varieties without a projective embedding. The equivalence
of statements uses the actual Chow reciprocity map and the full integral
degree sequence on the Wiesend side.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]

/-- A proper curve has no units at infinity. -/
theorem curveUnits_eq_bot_of_proper [IsCurve k p] [SmoothOfRelativeDimension 1 p] :
    curveUnits p = ⊥ := by
  rw [← curvePush_completion_ker p p (𝟙 _) (Category.id_comp _), curvePush_id]
  exact AddMonoidHom.ker_eq_bot _ Function.injective_id

/-- A proper scheme has no principal-unit contribution. -/
theorem wildSubgroup_eq_bot_of_proper : wildSubgroup p = ⊥ := by
  apply bot_unique
  apply (wildSubgroup_le_iff p _).mpr
  intro C
  refine (curveWild_le_curveUnits C.base).trans ?_
  rw [curveUnits_eq_bot_of_proper]
  exact bot_le

/-- Passing to tame classes is reversible for proper schemes. -/
def properTameEquiv : Classes p ≃+ TameClasses p :=
  AddEquiv.ofBijective (tameQuotient p)
    ⟨((tameQuotient p).ker_eq_bot_iff).mp
      ((tameQuotient_ker p).trans (wildSubgroup_eq_bot_of_proper p)),
      surjective_tameQuotient p⟩

@[simp]
theorem properTameEquiv_apply (a : Classes p) : properTameEquiv p a = tameQuotient p a := rfl

@[simp]
theorem properTameEquiv_symm_quotient (a : Classes p) :
    (properTameEquiv p).symm (tameQuotient p a) = a :=
  (properTameEquiv p).symm_apply_apply a

variable [IsIntegral X] [Smooth p] (z : Spec (.of Ω) ⟶ X)

local notation "ρ" => HigherDimensionalClassFieldTheory.reciprocity p z

/-- Transfer the full geometric theorem in either direction between
the two formulations of unramified class field theory. -/
theorem isClassFieldTheory_iff_geometricSequence :
    IsClassFieldTheory p z ↔ GeometricSequence p z := by
  constructor
  · intro h
    have := h.finite
    have : Finite (degree p).ker := Finite.of_injective _ (properDegreeZeroEquiv p).injective
    apply geometricSequence_of_compact
    · intro a b hab
      apply (properEquiv p).injective
      apply h.injective
      rwa [properEquiv_reciprocity, properEquiv_reciprocity]
    · exact (Set.toFinite _).isCompact
  · intro h
    obtain ⟨e, _⟩ := h.degreeZero
    have := ClassFormation.compactSpace_degreeKernel (profiniteDegree p z)
    have := e.symm.toHomeomorph.compactSpace
    have := discrete_classes p
    have : Finite (degree p).ker := finite_of_compact_of_discrete
    refine ⟨Finite.of_injective _ (properDegreeZeroEquiv p).symm.injective, ?_, ?_⟩
    · intro a b he
      apply (properEquiv p).symm.injective
      apply h.injective
      rwa [reciprocity_properEquiv_symm, reciprocity_properEquiv_symm]
    · apply DenseRange.of_comp (g := fun a : Classes p => Multiplicative.ofAdd (properEquiv p a))
      have he : (fun a : Classes p => ρ (properEquiv p a)) = reciprocity p z :=
        funext (properEquiv_reciprocity p z)
      change DenseRange (fun a : Classes p => ρ (properEquiv p a))
      rw [he]
      exact dense_reciprocity p z

/-- Smooth proper reciprocity follows from the tame theorem because all
the normalized closed curves are proper. -/
theorem proper_geometricSequence : GeometricSequence p z := by
  have h := (tame_correspondence p z).sequence
  have := h.finite
  apply geometricSequence_of_compact
  · intro a b he
    apply (properTameEquiv p).injective
    apply h.injective
    rw [properTameEquiv_apply, properTameEquiv_apply, tameReciprocity_mk, tameReciprocity_mk, he]
  · let f : (degree p).ker → (tameDegree p).ker :=
      fun x => ⟨properTameEquiv p x.val, x.property⟩
    have hi : Function.Injective f := fun _ _ he =>
      Subtype.ext ((properTameEquiv p).injective (congrArg Subtype.val he))
    have : Finite (degree p).ker := Finite.of_injective f hi
    exact (Set.toFinite _).isCompact

/-- Kato–Saito for all smooth proper integral varieties over finite
fields, with the original Chow-group statement. -/
theorem proper_isClassFieldTheory : IsClassFieldTheory p z :=
  (isClassFieldTheory_iff_geometricSequence p z).mpr (proper_geometricSequence p z)

end HigherDimensionalClassFieldTheory.Wiesend
