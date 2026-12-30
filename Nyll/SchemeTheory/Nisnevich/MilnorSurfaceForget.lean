/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceChange

/-! # Forgetting the modulus and generation of the kernel at the boundary -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) {I J : X.IdealSheafData}
    (hi : genericPoint X ∉ I.support) (hj : genericPoint X ∉ J.support) (i : I ≤ J) (n : ℕ)

local notation "F" => symbolsFunctor (n + 1)
local notation "ι" => kernel.ι (reduce (F) I)

omit [IsIntegral X] [IsNoetherian X] [IsNormal X] in
theorem away_top (x : X) : x ∉ (⊤ : X.IdealSheafData).support := by
  exact fun h => h

omit [IsIntegral X] [IsNoetherian X] [IsNormal X] in
theorem pointMap_inclusion_factor (x : X) (d : ℕ)
    (a : PointH (relative (F) I) x d) :
    pointMap (ι) x d a =
      milnorPointInclusionEquiv ⊤ x (away_top x) (n + 1) d
        (pointMap (relax (F) (le_top : I ≤ ⊤)) x d a) := by
  rw [milnorPointInclusionEquiv_apply, ← pointMap_comp, relax_ι]

include hd hi in
theorem pointMap_inclusion_surjective (x : closedPoints X) :
    Function.Surjective (pointMap (ι) x.val 1) := by
  intro a
  obtain ⟨b, rfl⟩ := (milnorPointInclusionEquiv ⊤ x.val (away_top x.val) (n + 1) 1).surjective a
  obtain ⟨c, rfl⟩ :=
    pointMap_relax_surjective hd hi (away_top (genericPoint X)) le_top n x b
  exact ⟨c, pointMap_inclusion_factor n x.val 1 c⟩

include hd hi in
theorem curveInclusion_surjective : Function.Surjective (Sheaf.H.map (ι) 1) :=
  curveChange_surjective hd (ι) (pointMap_inclusion_surjective hd hi n)

theorem curveInclusion_ker : (Sheaf.H.map (ι) 1).ker = (changeClass hd hi n ⊤).range := by
  have hη : Function.Surjective (pointMap (ι) (genericPoint X) 0) :=
    (milnorPointInclusionEquiv I (genericPoint X) hi (n + 1) 0).surjective
  have he : (localSumMap (ι) 1).ker = (localSumMap (relax (F) (le_top : I ≤ ⊤)) 1).ker := by
    rw [localSumMap, localSumMap, DirectSum.ker_map, DirectSum.ker_map]
    have h (x : closedPoints X) :
        (pointMap (ι) x.val 1).ker = (pointMap (relax (F) (le_top : I ≤ ⊤)) x.val 1).ker := by
      apply AddSubgroup.ext
      intro a
      rw [AddMonoidHom.mem_ker, pointMap_inclusion_factor, AddEquiv.map_eq_zero_iff]
      rfl
    simp only [h]
  rw [curveChange_ker hd _ hη, he,
    localSumMap_relax_ker hd hi (away_top (genericPoint X)) le_top,
    changeClass, AddMonoidHom.range_comp]

/-- The congruences for the new modulus on the old boundary components. -/
abbrev BoundaryChangeTerms (I J : X.IdealSheafData) :=
  ⨁ x : Boundary I, fractionCongruence X.functionField (J.stalkIdeal x.val.val) (n + 1)

/-- The classes of the fractional congruences supported on the boundary alone. -/
def boundaryChangeClass (J : X.IdealSheafData) :
    BoundaryChangeTerms n I J →+ Sheaf.H.{u + 1} (relative (F) I) 1 :=
  (changeClass hd hi n J).comp (extendAll (fun x : closedPoints X =>
    fractionCongruence X.functionField (J.stalkIdeal x.val) (n + 1)) (fun x => x.val ∈ I.support))

theorem boundaryChangeClass_range (J : X.IdealSheafData) :
    (boundaryChangeClass hd hi n J).range = (changeClass hd hi n J).range := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  rintro _ ⟨b, rfl⟩
  let A (x : closedPoints X) : Type u :=
    fractionCongruence X.functionField (J.stalkIdeal x.val) (n + 1)
  let P (x : closedPoints X) := x.val ∈ I.support
  refine ⟨restrictSum A P b, ?_⟩
  rw [boundaryChangeClass, AddMonoidHom.comp_apply, changeClass, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply]
  apply congrArg (localToGlobal _ _)
  apply DirectSum.ext
  intro x
  rw [changeLocal, DirectSum.map_apply, DirectSum.map_apply]
  by_cases hx : x.val ∈ I.support
  · rw [extendAll_apply A P _ x hx]
    rfl
  · rw [extendAll_apply_zero A P _ x hx, map_zero, AddMonoidHom.comp_apply]
    symm
    rw [← AddMonoidHom.mem_ker, curveRelativeComponent_ker hd I hi x (Nat.succ_pos n)]
    exact fractionCongruence_mono _ _ (show J.stalkIdeal x.val ≤ I.stalkIdeal x.val from
      le_top.trans (I.stalkIdeal_eq_top_of_notMem_support hx).ge) (b x).property

include hj in
theorem curveRelax_boundary_ker :
    (Sheaf.H.map (relax (F) i) 1).ker = (boundaryChangeClass hd hi n J).range := by
  rw [curveRelax_ker hd hi hj i, boundaryChangeClass_range]

theorem curveInclusion_boundary_ker :
    (Sheaf.H.map (ι) 1).ker = (boundaryChangeClass hd hi n ⊤).range := by
  rw [curveInclusion_ker hd hi, boundaryChangeClass_range]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
