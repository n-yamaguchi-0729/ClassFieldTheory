/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ConiveauTransition
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InverseLimit
public import Nyll.SchemeTheory.Nisnevich.MilnorPointInterior

/-! # The empty boundary and absolute Milnor cohomology -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich ProCGroups.InverseSystems
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable (X : Scheme.{u}) (d : ℕ)

local notation "F" => absolute (RingMilnor.symbolsFunctor d) X
local notation "T" => (⊤ : X.IdealSheafData)
local notation "U" => (⊤ : X.Opens)
local notation "ι" => kernel.ι (reduce (RingMilnor.symbolsFunctor d) T)

/-- With the unit ideal, the relative inclusion induces the
canonical identification with absolute Nisnevich cohomology. -/
def topClassesEquiv : Classes T d ≃+ Sheaf.H.{u + 1} F d := by
  have hz := isZero_milnorOnClosed_top X d
  have := kernel.ι_of_zero (hz.eq_of_tgt (reduce (RingMilnor.symbolsFunctor d) T) 0)
  exact ((cohomology X d).mapIso (asIso ι)).addCommGroupIsoToAddEquiv

theorem topClassesEquiv_local (a : ⨁ x : closedPoints X,
    PointH (relativeMilnor T d) x.val d) :
    topClassesEquiv X d (classesLocalMap T d a) =
      localToGlobal F d (localSumMap ι d a) :=
  localToGlobal_natural ι a

theorem modulus_top_unique (I : Modulus U) : I = trivialModulus U := by
  apply Subtype.ext
  change I.val = ⊤
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  exact ((isModulus_iff (U) _).mp I.property x trivial hx).elim

theorem projection_top_bijective :
    Function.Bijective (projection U d (trivialModulus U)) := by
  constructor
  · intro a b h
    apply classGroup_ext
    intro I
    rw [modulus_top_unique X I]
    exact h
  intro a
  have le (I : Modulus U) : T ≤ I.val := by
    rw [modulus_top_unique X I]
    exact le_rfl
  let f (I : Modulus U) := transition (le I) d a
  refine ⟨⟨fun i => f (OrderDual.ofDual i), ?_⟩, ?_⟩
  · intro i j h
    exact (DFunLike.congr_fun
      (transition_comp (le (OrderDual.ofDual j))
        (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h) d) a).symm
  · exact DFunLike.congr_fun (transition_id T d) a

/-- For the whole compactification the projective limit has just one stage. -/
def topProjectionEquiv : classGroup U d ≃ₜ+ Classes T d :=
  ⟨AddEquiv.ofBijective (projection U d (trivialModulus U)) (projection_top_bijective X d),
    continuous_projection U d (trivialModulus U), continuous_of_discreteTopology⟩

theorem topProjectionEquiv_apply (a : classGroup U d) :
    topProjectionEquiv X d a = projection U d (trivialModulus U) a := rfl

end HigherDimensionalClassFieldTheory.KatoSaito
