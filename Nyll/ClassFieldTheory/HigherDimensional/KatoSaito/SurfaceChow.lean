/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceAbsolute

/-! # The degree-two cohomological formula for arithmetic zero cycles -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open MilnorSupport RingMilnor
open scoped DirectSum

attribute [local instance] Scheme.smallNisnevichGrothendieck
    isIntegral_integralComponentAt Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable [IsNoetherian X] [IsNormal X] (hX : IsRegular X)

local notation "F" => absolute (symbolsFunctor 2) X
local notation "S" => ⨁ x : closedPoints X, PointH F x.val 2
local notation "δ" => coniveauDifferential F 1
local notation "V" c:max => integralComponentAt (Subtype.val c)
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (V c)

local notation "E" => closedCyclesEquiv p hd hX
local notation "H" => Sheaf.H F 2

/-- Forget supports after identifying the closed terms with cycles. -/
def absoluteCycle : ZeroCycle X →+ H :=
  (localToGlobal F 2).comp (E).symm.toAddMonoidHom

theorem absoluteCycle_surjective : Function.Surjective (absoluteCycle p hd hX) :=
  (localToGlobal_surjective (n := 2) hd.le F).comp (E).symm.surjective

variable [JacobsonSpace X] [QuasiCompact p]

theorem absoluteCycle_ker :
    (absoluteCycle p hd hX).ker = (IntegerChowZero.classOf p).ker := by
  classical
  have hδ : (localToGlobal F 2).ker = (δ).range :=
    localToGlobal_ker (n := 1) hd.le F
  rw [absoluteCycle, ← AddMonoidHom.comap_ker, hδ]
  apply le_antisymm
  · intro b hb
    obtain ⟨a, ha⟩ := (show (E).symm b ∈ (δ).range from hb)
    rw [← (E).apply_symm_apply b, ← ha, AddMonoidHom.mem_ker]
    clear ha hb b
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, zero_add]
    | of c a => rw [closedCyclesEquiv_differential, classOf_curvePrincipalCycle]
  · rw [classOf_ker_eq_curvePrincipal]
    refine iSup_le fun c => ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨a, rfl⟩ := (absoluteFunction hd c).surjective f
    exact ⟨DirectSum.of (fun q : PointOne X => PointH F q.val 1) c a,
      (E).eq_symm_apply.mpr (closedCyclesEquiv_differential p hd hX c a)⟩

/-- The top Nisnevich cohomology of Milnor K₂ agrees with the zeroth
Chow group. No properness or dominance over the integers is needed. -/
def chowEquiv : H ≃+ IntegerChowZero p :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (absoluteCycle_surjective p hd hX)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (absoluteCycle_ker p hd hX)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (IntegerChowZero.classOf_surjective p)))

theorem chowEquiv_cycle (a : ZeroCycle X) :
    chowEquiv p hd hX (absoluteCycle p hd hX a) = IntegerChowZero.classOf p a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (absoluteCycle_surjective p hd hX)
  change chowEquiv p hd hX (e (QuotientAddGroup.mk a)) = _
  rw [chowEquiv, AddEquiv.trans_apply, show e = QuotientAddGroup.quotientKerEquivOfSurjective _
    (absoluteCycle_surjective p hd hX) from rfl, AddEquiv.symm_apply_apply]
  rfl

theorem chowEquiv_symm_classOf (a : ZeroCycle X) :
    (chowEquiv p hd hX).symm (IntegerChowZero.classOf p a) = absoluteCycle p hd hX a :=
  (chowEquiv p hd hX).symm_apply_eq.mpr (chowEquiv_cycle p hd hX a).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
