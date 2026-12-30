/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularComponent
public import Nyll.SchemeTheory.Nisnevich.HenselianPoint

/-! # The closed component on a one-dimensional local integral scheme

The generic point is the entire punctured spectrum. In particular the
point component at the closed point is the localization boundary.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {R : Type u} [CommRing R] {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

section Local

variable [IsLocalRing R] (e : Spec (.of R) ≅ X)

theorem closedPoint_unique (x : closedPoints X) :
    x.val = e.hom (closedPoint R) := by
  have h : e.hom (e.inv x.val) ⤳ e.hom (closedPoint R) :=
    (specializes_closedPoint _).map e.hom.continuous
  rw [Scheme.inv_hom_apply] at h
  exact (Set.mem_singleton_iff.mp
    ((mem_closedPoints_iff.mp x.property).closure_subset h.mem_closure)).symm

variable [IsIntegral X] (hd : height (genericPoint X) = 1) (x : closedPoints X)

include hd e in
theorem punctured_le_of_generic_mem {A : X.Opens} (h : genericPoint X ∈ A) :
    punctured {x} ≤ A := by
  intro y hy
  by_cases he : genericPoint X = y
  · exact he ▸ h
  let z : closedPoints X := ⟨y, mem_closedPoints_iff.mpr
    (isClosed_of_strict_specialization hd.le (genericPoint_specializes y) he)⟩
  have hz : x.val = y := (closedPoint_unique e x).trans (closedPoint_unique e z).symm
  exact ((mem_punctured _ _).mp hy x (Finset.mem_singleton_self _) hz).elim

include e in
theorem genericSection_punctured_surjective :
    Function.Surjective (genericSection G (punctured {x}) ((genericOne hd).mem_punctured {x})) := by
  intro a
  obtain ⟨A, h, s, hs⟩ := exists_genericSection a
  exact ⟨_, (genericSection_res ((genericOne hd).mem_punctured _) (punctured_le_of_generic_mem
    e hd x h) s).trans hs⟩

end Local

variable [IsIntegral X] [IsNoetherian X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (x : closedPoints X) {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I

local notation "B" => punctured (Singleton.singleton x)

theorem curveRelativeComponent_punctured_section (s : (𝓖).obj.obj (op (testObj (B)))) :
    curveRelativeComponent hd I hi x d
      (milnorGenericRelativeEquiv I hi d
        (genericSection (𝓖) (B) ((genericOne hd).mem_punctured _) s)) =
      closedPointLocalEquiv (𝓖) x 1 (relSectionBoundary (𝓖) (le_top : (B) ≤ ⊤) s) := by
  rw [curveRelativeComponent_apply, curveRelativeDifferential_apply, AddEquiv.symm_apply_apply]
  have h := pointBoundary_genericSection hd ((genericOne hd).mem_punctured {x}) s
  have he := h.trans (fromFinite_singleton x
    (relSectionBoundary (𝓖) (le_top : (B) ≤ ⊤) s))
  exact congrArg (closedPointLocalEquiv (𝓖) x 1)
    ((congrArg (projection (𝓖) x 1) he).trans (projection_pointIn _))

theorem curveRelativeComponent_closedPointBoundary (a : OpenH (𝓖) (B) 0) :
    curveRelativeComponent hd I hi x d
      (milnorGenericRelativeEquiv I hi d (genericSection (𝓖) (B) ((genericOne hd).mem_punctured _)
        (cohomologyZeroEquiv (testObj (B)) (𝓖) a))) = closedPointBoundary (𝓖) x 0 a := by
  rw [curveRelativeComponent_punctured_section]
  exact congrArg (closedPointLocalEquiv (𝓖) x 1) (congrArg
    (relBoundary (𝓖) (le_top : (B) ≤ ⊤) 0)
    ((cohomologyZeroEquiv (testObj (B)) (𝓖)).symm_apply_apply a))

variable [HenselianLocalRing R] (e : Spec (.of R) ≅ X)

include e in
theorem curveRelativeComponent_surjective_of_henselian :
    Function.Surjective (curveRelativeComponent hd I hi x d) := by
  intro z
  obtain ⟨a, rfl⟩ := closedPointBoundary_surjective_of_henselian e (𝓖) x 0 z
  exact ⟨_, curveRelativeComponent_closedPointBoundary hd I hi x a⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
