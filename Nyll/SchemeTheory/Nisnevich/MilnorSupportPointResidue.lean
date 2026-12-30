/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPoint
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow

/-! # The residue on the local group at the closed point of a DVR

The map is normalized using a uniformizer in the first slot. Its
degree-one and degree-two versions recover the valuation and tame
symbol respectively.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

local notation "D" => Spec (CommRingCat.of R)
local notation "P" => punctured {closedPointOfLocal R}

open RingMilnor.DVR

variable (n : ℕ)

local notation "G" => absolute (symbolsFunctor (n + 1)) (D)

/-- The residue isomorphism on the closed-point group in the localization sequence. -/
def closedResidueEquiv : ClosedPointH (G) (closedPointOfLocal R) 1 ≃+ K (ResidueField R) n :=
  (toClosedPointEquiv R F (G) 1).symm.trans (residueEquiv (𝟙 (D)) F n)

/-- The residue isomorphism on the local cohomology group at the closed point. -/
def pointResidueEquiv : PointH (G) (closedPointOfLocal R).val 1 ≃+ K (ResidueField R) n :=
  (closedPointLocalEquiv (G) (closedPointOfLocal R) 1).symm.trans (closedResidueEquiv R F n)

/-- A rational class as a section on the punctured spectrum. -/
def rationalSection : K F (n + 1) →+ (G).obj.obj (op (testObj (P))) :=
  ((G).obj.map (punctureComparison R F).op).hom.comp
    (affineClass (atFraction (𝟙 (D)) F) (n + 1))

theorem closedResidueEquiv_boundary (x : K F (n + 1)) :
    closedResidueEquiv R F n
      (relSectionBoundary (G) (le_top : (P) ≤ ⊤) (rationalSection R F n x)) =
        tameResidue R F n x := by
  have h : relSectionBoundary (G) (le_top : (P) ≤ ⊤) (rationalSection R F n x) =
      toClosedPointEquiv R F (G) 1 (sectionBoundary (𝟙 (D)) F n x) :=
    supportSectionBoundary_natural _ _ _ _ (punctureComparison_comp R F)
      (affineClass (atFraction (𝟙 (D)) F) (n + 1) x)
  rw [h, closedResidueEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    residueEquiv_sectionBoundary]

/-- The class in degree-zero cohomology on the puncture. -/
def rationalCohomology : K F (n + 1) →+ OpenH (G) (P) 0 :=
  (cohomologyZeroEquiv _ _).symm.toAddMonoidHom.comp (rationalSection R F n)

theorem rationalCohomology_bijective : Function.Bijective (rationalCohomology R F n) :=
  (cohomologyZeroEquiv (testObj (P)) (G)).symm.bijective.comp
    ((ConcreteCategory.bijective_of_isIso ((G).obj.map (punctureComparison R F).op)).comp
      (affineClass_bijective_of_field (n + 1) (atFraction (𝟙 (D)) F)))

/-- Connect a rational class on the punctured spectrum and pass to the local group. -/
def rationalBoundary : K F (n + 1) →+ PointH (G) (closedPointOfLocal R).val 1 :=
  (closedPointLocalEquiv (G) (closedPointOfLocal R) 1).toAddMonoidHom.comp
    ((relSectionBoundary (G) (le_top : (P) ≤ ⊤)).comp (rationalSection R F n))

theorem closedPointBoundary_rationalCohomology (x : K F (n + 1)) :
    closedPointBoundary (G) (closedPointOfLocal R) 0 (rationalCohomology R F n x) =
      rationalBoundary R F n x := rfl

theorem pointResidueEquiv_boundary (x : K F (n + 1)) :
    pointResidueEquiv R F n (rationalBoundary R F n x) = tameResidue R F n x := by
  let e := closedPointLocalEquiv (G) (closedPointOfLocal R) 1
  let c : ClosedPointH (G) (closedPointOfLocal R) 1 :=
    relSectionBoundary (G) (le_top : (P) ≤ ⊤) (rationalSection R F n x)
  exact (congrArg (closedResidueEquiv R F n) (e.symm_apply_apply c)).trans
    (closedResidueEquiv_boundary R F n x)

theorem pointResidueEquiv_closedPointBoundary (x : K F (n + 1)) :
    pointResidueEquiv R F n
      (closedPointBoundary (G) (closedPointOfLocal R) 0 (rationalCohomology R F n x)) =
        tameResidue R F n x :=
  pointResidueEquiv_boundary R F n x

theorem rationalBoundary_surjective : Function.Surjective (rationalBoundary R F n) := by
  intro y
  obtain ⟨x, hx⟩ := tameResidue_surjective R F n (pointResidueEquiv R F n y)
  exact ⟨x, (pointResidueEquiv R F n).injective
    ((pointResidueEquiv_boundary R F n x).trans hx)⟩

theorem rationalBoundary_units (a : Fin (n + 1) → Rˣ) :
    rationalBoundary R F n (symbol (unitInField R F ∘ a)) = 0 := by
  apply (pointResidueEquiv R F n).injective
  rw [pointResidueEquiv_boundary, tameResidue_units, map_zero]

variable {π : R} (hπ : Irreducible π)

theorem rationalBoundary_uniformizer (a : Fin n → Rˣ) :
    pointResidueEquiv R F n
      (rationalBoundary R F n (symbol (Fin.cons (uniformizer F hπ) (unitInField R F ∘ a)))) =
        symbol (residueUnit R ∘ a) :=
  (pointResidueEquiv_boundary R F n _).trans (tameResidue_uniformizer F hπ a)

theorem rationalBoundary_order (x : K F 1) :
    intEquiv (ResidueField R) (pointResidueEquiv R F 0 (rationalBoundary R F 0 x)) =
      ord F hπ (unitsEquiv F x).toMul := by
  rw [pointResidueEquiv_boundary, intEquiv_tameResidue F hπ]

theorem rationalBoundary_pair (x y : Fˣ) :
    (unitsEquiv (ResidueField R) (pointResidueEquiv R F 1
      (rationalBoundary R F 1 (symbol (Fin.cons x (fun _ => y)))))).toMul =
        ((-1 : (ResidueField R)ˣ) ^ (ord F hπ x * ord F hπ y) *
          angular F hπ y ^ ord F hπ x) / angular F hπ x ^ ord F hπ y := by
  rw [pointResidueEquiv_boundary, tameResidue_pair F hπ]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
