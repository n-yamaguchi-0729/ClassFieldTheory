/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianIdeles
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.IdeleConstantExtension

/-! # Enlarging algebraic constants on open and henselian classes

Reindex the unchanged completed fields and hence their unchanged
relative separable closures. The interior unit subgroup and principal
idèles correspond, giving isomorphisms before and after passage to
the open-curve classes. -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k C K : Type*} [Field k] [Field C] [Field K]
    [Algebra k C] [Algebra k K] [Algebra C K] [IsScalarTower k C K] [Algebra.IsIntegral k C]
    {I : Type*} (v : I → Place k K) (w : I → Place C K)
    (h : ∀ i, (w i).forgetConstants (K := k) = v i)

include h in
theorem forgetConstants_mem_range_iff (t : Place C K) :
    t.forgetConstants (K := k) ∈ Set.range v ↔ t ∈ Set.range w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Place.constantFieldEquiv k C (F' := K)).symm.injective ((h i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩

include h in
/-- Reindexing the places preserves precisely the henselian components. -/
theorem constantEquiv_mem_henselianIdeles_iff (a : IdeleGroup k K) :
    IdeleGroup.constantEquiv k C K a ∈ henselianIdeles w ↔ a ∈ henselianIdeles v := by
  constructor
  · intro ha u hu
    obtain ⟨t, rfl⟩ := (Place.constantFieldEquiv k C (F' := K)).symm.surjective u
    exact ha t (mt (forgetConstants_mem_range_iff v w h t).mpr hu)
  · intro ha t ht
    exact ha _ (mt (forgetConstants_mem_range_iff v w h t).mp ht)

include h in
theorem constantEquiv_mem_interiorUnits_iff (a : IdeleGroup k K) :
    IdeleGroup.constantEquiv k C K a ∈ interiorUnits w ↔ a ∈ interiorUnits v := by
  constructor
  · intro ha
    constructor
    · intro u
      obtain ⟨t, rfl⟩ := (Place.constantFieldEquiv k C (F' := K)).symm.surjective u
      exact ha.1 t
    · intro u hu
      obtain ⟨t, rfl⟩ := (Place.constantFieldEquiv k C (F' := K)).symm.surjective u
      exact ha.2 t (mt (forgetConstants_mem_range_iff v w h t).mpr hu)
  · intro ha
    exact ⟨fun t => ha.1 (t.forgetConstants (K := k)), fun t ht =>
      ha.2 _ (mt (forgetConstants_mem_range_iff v w h t).mp ht)⟩

variable [HasPrincipalDivisors k K] [HasPrincipalDivisors C K]

include h in
theorem map_interiorUnitClasses_constantEquiv :
    (interiorUnitClasses v).map (IdeleClassGroup.constantEquiv k C K).toMonoidHom =
      interiorUnitClasses w := by
  ext a
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, (constantEquiv_mem_interiorUnits_iff v w h b).mpr hb,
      (IdeleClassGroup.constantEquiv_mk k C K b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨d, rfl⟩ := (IdeleGroup.constantEquiv k C K).surjective b
    exact ⟨_, ⟨_, (constantEquiv_mem_interiorUnits_iff v w h d).mp hb, rfl⟩,
      IdeleClassGroup.constantEquiv_mk k C K d⟩

/-- The open-curve classes are intrinsic under change of constants. -/
def openCurveConstantEquiv (h : ∀ i, (w i).forgetConstants (K := k) = v i) :
    OpenCurveClasses v ≃ₜ* OpenCurveClasses w :=
  ProCGroups.QuotientGroup.congrₜ _ _ (IdeleClassGroup.constantEquiv k C K)
    (map_interiorUnitClasses_constantEquiv v w h)

theorem openCurveConstantEquiv_idele (a : IdeleGroup k K) :
    openCurveConstantEquiv v w h (openCurveIdele v a) =
      openCurveIdele w (IdeleGroup.constantEquiv k C K a) := rfl

theorem openCurveConstantEquiv_mem_henselian_iff (a : OpenCurveClasses v) :
    openCurveConstantEquiv v w h a ∈ henselianOpenCurveClasses w ↔
      a ∈ henselianOpenCurveClasses v := by
  obtain ⟨b, rfl⟩ := surjective_openCurveIdele v a
  rw [openCurveConstantEquiv_idele, openCurveIdele_mem_henselian_iff,
    openCurveIdele_mem_henselian_iff, constantEquiv_mem_henselianIdeles_iff v w h]

omit [HasPrincipalDivisors k K] [HasPrincipalDivisors C K] in
theorem constantEquiv_placeIdele (t : Place C K) (x : t.adicCompletionˣ) :
    IdeleGroup.constantEquiv k C K
        (IdeleGroup.placeIdele (t.forgetConstants (K := k)) x) =
      IdeleGroup.placeIdele t x := by
  apply IdeleGroup.ext
  intro u
  change IdeleGroup.component (u.forgetConstants (K := k))
    (IdeleGroup.placeIdele (t.forgetConstants (K := k)) x) = _
  by_cases hu : u = t
  · subst u
    erw [IdeleGroup.component_placeIdele_same, IdeleGroup.component_placeIdele_same]
  have he : u.forgetConstants (K := k) ≠ t.forgetConstants :=
    (Place.constantFieldEquiv k C (F' := K)).symm.injective.ne hu
  erw [IdeleGroup.component_placeIdele_of_ne _ _ _ he,
    IdeleGroup.component_placeIdele_of_ne _ _ _ hu]
  rfl

theorem openCurveConstantEquiv_point (i : I) :
    openCurveConstantEquiv v w h (openCurvePoint v i) = openCurvePoint w i := by
  change openCurveConstantEquiv v w h
    (openCurveIdele v (IdeleGroup.placeIdele (v i) (placeUniformizer (v i)))) = _
  rw [← h i, openCurveConstantEquiv_idele]
  erw [constantEquiv_placeIdele (k := k) (w i) (placeUniformizer (w i))]
  rfl

end FunctionField.RayClass
