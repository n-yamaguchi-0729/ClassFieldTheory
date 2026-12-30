/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InverseLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleExtension

/-! # Local criterion for the map from Wiesend to Kato–Saito classes

For compatible maps on zero cycles, existence of the continuous map on
the henselian idèles is equivalent to the individual curve tests. We keep
the actual cycle maps as data, separate from any assertion of reciprocity. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Mixed

variable {Y : Scheme.{u}} {U : Y.Opens} {d : ℕ}
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable (c : ∀ I : Modulus U, ZeroCycle U.toScheme →+ Classes I.val d)
    (ht : ∀ {I J : Modulus U} (e : I ≤ J) (a : ZeroCycle U.toScheme),
      transition (I := I.val) (J := J.val) e d (c I a) = c J a)

/-- Regard a compatible system of cycle maps as a tower of cycle homomorphisms. -/
def cycleFamily (ht : ∀ {I J : Modulus U} (e : I ≤ J) (a : ZeroCycle U.toScheme),
    transition (I := I.val) (J := J.val) e d (c I a) = c J a)
    (hr : ∀ I, RespectsCurveRelations p (c I)) : CycleFamily p (classSystem U d) where
  map i := c (OrderDual.ofDual i)
  compatible i j hij := funext (ht (I := OrderDual.ofDual j) (J := OrderDual.ofDual i) hij)
  respects i := hr (OrderDual.ofDual i)

variable (hr : ∀ I, RespectsCurveRelations p (c I))

/-- Extend the cycle classes continuously over the completed local fields. -/
def fromWiesend : Wiesend.Mixed.Classes p →ₜ+ classGroup U d :=
  (cycleFamily p c ht hr).fromWiesend

/-- Restrict the comparison to henselian idèles. -/
def fromHenselian : HenselianClasses p →ₜ+ classGroup U d :=
  (cycleFamily p c ht hr).fromHenselian

theorem fromHenselian_apply (a : HenselianClasses p) :
    fromHenselian p c ht hr a = fromWiesend p c ht hr (henselianInclusion p a) := rfl

@[simp]
theorem projection_fromWiesend_cycles (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U d I (fromWiesend p c ht hr (cycles p a)) = c I a :=
  congrArg ((classSystem U d).projection (OrderDual.toDual I))
    ((cycleFamily p c ht hr).fromWiesend_cycles a)

@[simp]
theorem projection_fromHenselian_cycles (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U d I (fromHenselian p c ht hr (henselianCycles p a)) = c I a := by
  rw [fromHenselian_apply, henselianInclusion_cycles, projection_fromWiesend_cycles]

include ht in
/-- Simultaneous extension requires no uniform modulus across the curves. -/
theorem henselian_lift_iff :
    (∃! g : HenselianClasses p →ₜ+ classGroup U d, ∀ I a,
      projection U d I (g (henselianCycles p a)) = c I a) ↔
        ∀ I, RespectsCurveRelations p (c I) := by
  let proj (I : Modulus U) : classGroup U d →ₜ+ Classes I.val d :=
    ⟨projection U d I, continuous_projection U d I⟩
  constructor
  · rintro ⟨g, he, -⟩ I
    let f := (proj I).comp g
    let V : OpenAddSubgroup (HenselianClasses p) :=
      ⟨f.toAddMonoidHom.ker, (isOpen_discrete {0}).preimage f.continuous⟩
    let W := (henselianOpenEquiv p).symm V
    apply (respectsCurveRelations_iff p _).mpr
    refine ⟨restrictToCurves p W, ?_⟩
    rw [curveRelations_eq]
    intro a ha
    rw [AddMonoidHom.mem_ker, ← he]
    apply (mem_henselianOpenEquiv_symm p V _).mp
    rw [henselianInclusion_cycles]
    exact curveSubgroup_le_restriction p W ha
  · intro hc
    refine ⟨fromHenselian p c ht hc, projection_fromHenselian_cycles p c ht hc, ?_⟩
    intro g hg
    ext a
    apply classGroup_ext
    intro I
    obtain ⟨t, -, hu⟩ := (respectsCurveRelations_iff_henselian p (c I)).mp (hc I)
    exact DFunLike.congr_fun
      ((hu ((proj I).comp g) (hg I)).trans (hu ((proj I).comp (fromHenselian p c ht hc))
        (projection_fromHenselian_cycles p c ht hc I)).symm) a

end HigherDimensionalClassFieldTheory.KatoSaito
