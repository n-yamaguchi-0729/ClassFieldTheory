/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalChow
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OrdinaryNorm

/-! # Arbitrary number field norms and proper pushforwards of arithmetic cycles -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open IdeleGroup

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q] (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

include hf

omit [IsIntegral X] [FiniteDimensional K L] in
include q in
theorem finite_of_proper_number_model : IsFinite f := by
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective i).mpr
    ⟨inferInstance, surjective_numberRing_of_proper L i q⟩
  have : Module.Finite (𝓞 K) (𝓞 L) := HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite (f ≫ j) := by rw [hf]; infer_instance
  exact IsFinite.of_comp f j

local notation "E" => horizontalClassGroupEquiv K j p
local notation "F" => horizontalClassGroupEquiv L i q
local notation "N" => Arithmetic.ordinaryNorm K L

/-- Passing from the ideal norm to the pushforward on zero-cycles.
Ramified and non-Galois extensions are allowed. -/
theorem horizontalClassGroupEquiv_symm_norm (a : ClassGroup (𝓞 L)) :
    letI := finite_of_proper_number_model K j L i q f hf
    (E).symm (Additive.ofMul (N a)) =
      IntegerChowZero.push q p f (specULiftZIsTerminal.hom_ext _ _)
        ((F).symm (Additive.ofMul a)) := by
  have := finite_of_proper_number_model K j L i q f hf
  obtain ⟨b, rfl⟩ := idealClass_surjective (K := L) a
  rw [Arithmetic.ordinaryNorm_idealClass, horizontalClassGroupEquiv_symm_idealClass,
    horizontalClassGroupEquiv_symm_idealClass, ← toChowZero_push,
    push_fromNumberIdeleClass K j p L i q f hf, ideleClassNorm_mk]

/-- Passing from the pushforward on zero-cycles to the ideal norm. -/
theorem horizontalClassGroupEquiv_push (a : IntegerChowZero q) :
    letI := finite_of_proper_number_model K j L i q f hf
    E (IntegerChowZero.push q p f (specULiftZIsTerminal.hom_ext _ _) a) =
      Additive.ofMul (N (F a).toMul) := by
  have := finite_of_proper_number_model K j L i q f hf
  symm
  rw [← AddEquiv.symm_apply_eq, horizontalClassGroupEquiv_symm_norm K j p L i q f hf]
  exact congrArg (IntegerChowZero.push q p f (specULiftZIsTerminal.hom_ext _ _))
    ((F).symm_apply_apply a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
