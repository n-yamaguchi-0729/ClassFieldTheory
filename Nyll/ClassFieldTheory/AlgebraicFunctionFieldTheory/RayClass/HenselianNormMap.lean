/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianQuotient

/-! # Norms of henselian and complete open-curve classes -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    {I J : Type*} (v : I → Place k K) (w : J → Place k L)
    (h : ∀ j, (w j).restrict K ∈ Set.range v)

include h in
theorem norm_mem_interiorUnits {a : IdeleGroup k L} (ha : a ∈ interiorUnits w) :
    IdeleGroup.norm (K := K) a ∈ interiorUnits v := by
  refine ⟨fun u => IdeleGroup.normComponent_mem_localUnits u a fun s _ => ha.1 s, ?_⟩
  intro u hu
  rw [← IdeleGroup.component_apply, IdeleGroup.component_norm]
  refine Finset.prod_eq_one fun s _ => ?_
  have hs : s.val ∉ Set.range w := by
    rintro ⟨j, hj⟩
    have hi : (w j).restrict K = u := by
      rw [hj]
      exact (Place.mem_fiberOver u).mp s.property
    exact hu (hi ▸ h j)
  rw [ha.2 s.val hs, map_one]

variable [Finite k] [Algebra.EssFiniteType k K] [HasPrincipalDivisors k K]
    [HasPrincipalDivisors k L] (hd : Algebra.trdeg k K = 1)

include h in
theorem norm_mem_interiorUnitClasses {a : IdeleClassGroup k L} (ha : a ∈ interiorUnitClasses w) :
    IdeleClassGroup.normOfTrdegEqOne hd a ∈ interiorUnitClasses v := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨_, norm_mem_interiorUnits v w h hb, (IdeleClassGroup.normOfTrdegEqOne_mk hd b).symm⟩

/-- The completed norm on the open-curve class groups. -/
def openCurveNorm (h : ∀ j, (w j).restrict K ∈ Set.range v) (hd : Algebra.trdeg k K = 1) :
    OpenCurveClasses w →* OpenCurveClasses v :=
  QuotientGroup.map _ _ (IdeleClassGroup.normOfTrdegEqOne hd) fun _ ha =>
    norm_mem_interiorUnitClasses v w h hd ha

theorem openCurveNorm_idele (a : IdeleGroup k L) :
    openCurveNorm v w h hd (openCurveIdele w a) =
      openCurveIdele v (IdeleGroup.norm (K := K) a) := rfl

theorem continuous_openCurveNorm : Continuous (openCurveNorm v w h hd) := by
  apply (QuotientGroup.isQuotientMap_mk (interiorUnitClasses w)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp
    (IdeleClassGroup.continuous_normOfTrdegEqOne (L := L) hd)

theorem openCurveNorm_mem_henselian {a : OpenCurveClasses w}
    (ha : a ∈ henselianOpenCurveClasses w) :
    openCurveNorm v w h hd a ∈ henselianOpenCurveClasses v := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨_, norm_mem_henselianIdeles hd v w h hb, rfl⟩

/-- The restriction of the completed norm to henselian classes. -/
def henselianNorm (h : ∀ j, (w j).restrict K ∈ Set.range v) (hd : Algebra.trdeg k K = 1) :
    henselianOpenCurveClasses w →ₜ* henselianOpenCurveClasses v where
  toMonoidHom := ((openCurveNorm v w h hd).comp (henselianOpenCurveClasses w).subtype).codRestrict _
    fun a => openCurveNorm_mem_henselian v w h hd a.property
  continuous_toFun := ((continuous_openCurveNorm v w h hd).comp continuous_subtypeVal).subtype_mk _

theorem henselianNorm_val (a : henselianOpenCurveClasses w) :
    (henselianNorm v w h hd a).val = openCurveNorm v w h hd a.val := rfl

end FunctionField.RayClass
