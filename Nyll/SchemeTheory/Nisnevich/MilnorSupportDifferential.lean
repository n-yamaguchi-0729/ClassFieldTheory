/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportProjection
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedChart
public import Nyll.SchemeTheory.Nisnevich.MilnorGeneric
public import Nyll.SchemeTheory.Nisnevich.PointBoundary

/-! # The closed-point components of the coniveau differential of a curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor Order

variable [IsIntegral X] [NoetherianSpace X]
    (hd : height (genericPoint X) = 1) (x : closedPoints X)
    {S : Finset (closedPoints X)} {n : ℕ}

local notation "𝓕" => absolute (symbolsFunctor (n + 1)) X
local notation "η" => genericPoint X

omit [NoetherianSpace X] in
/-- The dimension-one point at the generic point of an integral curve. -/
def genericOne : PointOne X := ⟨genericPoint X, hd⟩

include hd in
theorem exists_finite_representative {d : ℕ} (a : K X.functionField d) :
    ∃ (S : Finset (closedPoints X)) (h : η ∈ punctured S) (b : K Γ(X, punctured S) d),
      RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom d b = a := by
  obtain ⟨D, hD, b, rfl⟩ := exists_milnorGerm (genericPoint X) a
  obtain ⟨T, ht⟩ := (genericOne hd).exists_punctured_subset hD
  have i : punctured T ≤ D := by
    intro z hz
    rcases ht hz with h | h
    · exact h
    exact ((mem_awayPoint _ _).mp h (genericPoint_specializes z)).elim
  have h : genericPoint X ∈ punctured T := (genericOne hd).mem_punctured _
  exact ⟨T, h, _, milnorGerm_res h i b⟩

/-- The component at a fixed closed point of the actual coniveau differential,
with its source identified with the Milnor group of the function field. -/
def localDifferential (n : ℕ) :
    K X.functionField (n + 1) →+ ClosedPointH (absolute (symbolsFunctor (n + 1)) X) x 1 :=
  let F := absolute (symbolsFunctor (n + 1)) X
  (projection F x 1).comp ((pointBoundary F (genericOne hd) 0).comp
    (milnorGenericEquiv X (n + 1)).symm.toAddMonoidHom)

theorem pointBoundary_genericSection (h : η ∈ punctured S)
    (s : G.obj.obj (op (testObj (punctured S)))) :
    pointBoundary G (genericOne hd) 0 (genericSection G (punctured S) h s) =
      fromFinite G S 1 (relSectionBoundary G (le_top : punctured S ≤ ⊤) s) := by
  let c := (genericSectionEquiv G (punctured S)).symm s
  have he : closureForget G (η) (punctured S) 0 c =
      (cohomologyZeroEquiv (testObj (punctured S)) G).symm s := by
    apply (cohomologyZeroEquiv (testObj (punctured S)) G).injective
    rw [AddEquiv.apply_symm_apply]
    exact (genericSectionEquiv G (punctured S)).apply_symm_apply s
  exact (pointBoundary_class (genericOne hd) c).trans (congrArg (finiteBoundary G S 0) he)

theorem pointBoundary_germ (h : η ∈ punctured S) (a : K Γ(X, punctured S) (n + 1)) :
    pointBoundary (𝓕) (genericOne hd) 0
        ((milnorGenericEquiv X (n + 1)).symm
          (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom (n + 1) a)) =
      fromFinite (𝓕) S 1 (relSectionBoundary (𝓕) (le_top : punctured S ≤ ⊤)
        (milnorOpenSection (punctured S) (n + 1) a)) := by
  rw [milnorGenericEquiv_symm_germ]
  exact pointBoundary_genericSection hd h (milnorOpenSection (punctured S) (n + 1) a)

theorem localDifferential_germ (h : η ∈ punctured S) (a : K Γ(X, punctured S) (n + 1)) :
    localDifferential hd x n
        (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom (n + 1) a) =
      projection (𝓕) x 1 (fromFinite (𝓕) S 1
        (relSectionBoundary (𝓕) (le_top : punctured S ≤ ⊤)
          (milnorOpenSection (punctured S) (n + 1) a))) :=
  congrArg (projection (𝓕) x 1) (pointBoundary_germ hd h a)

theorem onFinite_localDifferential_germ {y : U.left} (c : Centre U x y)
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val)
    (h : η ∈ punctured S) (a : K Γ(X, punctured S) (n + 1)) :
    onFinite (𝓕) U c.outside 1 (localDifferential hd x n
        (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom (n + 1) a)) =
      supportSectionBoundary (𝓕) (openInclusion U (awayPoint y))
        ((𝓕).obj.map (toOpen U (c.outside_support he)).op
          (milnorOpenSection (punctured S) (n + 1) a)) := by
  let s := milnorOpenSection (punctured S) (n + 1) a
  let b : FiniteSupportH (𝓕) S 1 := relSectionBoundary (𝓕) (le_top : punctured S ≤ ⊤) s
  exact (congrArg (onFinite (𝓕) U c.outside 1) (localDifferential_germ hd x h a)).trans
    ((onFinite_projection (c.outside_support he) c.outside he b).trans
      (onFinite_boundary (c.outside_support he) s))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
