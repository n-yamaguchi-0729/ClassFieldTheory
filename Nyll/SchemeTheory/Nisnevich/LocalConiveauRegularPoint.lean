/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularCurve

/-! # A canonical point symbol from the preceding two codimensions

The maps obtained from regular local curves agree by comparing them
on regular surface sections. Thus the closed residue field contributes
canonically to punctured and supported cohomology.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

local notation "R" => X.presheaf.stalk x

open RingMilnor RingMilnor.Surface DirectSum

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsNoetherian X] {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (b : LowerSymbols F x r n)

open Puncture (Germ)

namespace LowerSymbols

open Section

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

/-- The contribution of one regular curve, factored through residue. -/
def curveMap (C : Ideal (X.presheaf.stalk x)) (hc : RegularSection C 1) :
    K (X.residueField x) n →+ Germ F x (r + 1) :=
  (b.exists_curveMap hd hc).choose

theorem curveMap_residue {C : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1)
    (a : K (X.residueField (sectionPoint (s := 1) hd hc).val) (n + 1)) :
    b.curveMap hd C hc (milnorResidue (immediate_of_coheight
        (sectionPoint (s := 1) hd hc).property.2 hd (sectionPoint (s := 1) hd hc).property.1) n a) =
      b.curveAt hd (sectionPoint (s := 1) hd hc) a :=
  (b.exists_curveMap hd hc).choose_spec a

theorem compatibleOnSections : Gersten.CompatibleOnSections (b.curveMap hd) := by
  intro J hj
  have := hj.1
  refine ⟨b.sectionMap hj hd, b.sectionMap_residues hj hd, ?_⟩
  intro f a
  let p := f.branch
  let j : PrimeSpectrum (R) := ⟨J, hj.isPrime⟩
  let u := Gersten.flagTerm f (RingMilnor.map (Ideal.Quotient.mk J) n a)
  let z := RingMilnor.map (curveEquiv x j p.val).toRingHom (n + 1) u
  refine (b.sectionMap_single hj hd p u).trans ?_
  refine (b.curveMap_residue hd (Gersten.regularSection_flagIdeal J f) z).symm.trans ?_
  exact congrArg (b.curveMap hd (Gersten.flagIdeal J f) (Gersten.regularSection_flagIdeal J f))
    (residue_flagTerm hj hd f a)

theorem curveMap_eq {C D : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1)
    (hd' : RegularSection D 1) : b.curveMap hd C hc = b.curveMap hd D hd' :=
  Gersten.curveMap_eq (b.curveMap hd) (b.compatibleOnSections hd) (local_dimension hd) hc hd'

include hd in
omit [IsNoetherian X] in
theorem exists_regular_curve : ∃ C : Ideal (X.presheaf.stalk x), RegularSection C 1 := by
  obtain ⟨C, hc, _⟩ := (regularSection_bot (local_dimension hd)).exists_curve (by omega)
  exact ⟨C, hc⟩

/-- The canonical residue-field symbol on the punctured local scheme. -/
def symbolGerm : K (X.residueField x) n →+ Germ F x (r + 1) :=
  b.curveMap hd (exists_regular_curve hd).choose (exists_regular_curve hd).choose_spec

theorem symbolGerm_eq {C : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1) :
    b.symbolGerm hd = b.curveMap hd C hc :=
  b.curveMap_eq hd _ hc

/-- The canonical residue-field symbol in cohomology supported at the point. -/
def symbolPoint : K (X.residueField x) n →+ PointH F x (r + 2) :=
  (Puncture.germBoundary F x (r + 1)).comp (b.symbolGerm hd)

theorem symbolGerm_residue {C : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1)
    (a : K (X.residueField (sectionPoint (s := 1) hd hc).val) (n + 1)) :
    b.symbolGerm hd (milnorResidue (immediate_of_coheight
        (sectionPoint (s := 1) hd hc).property.2 hd (sectionPoint (s := 1) hd hc).property.1) n a) =
      b.curveAt hd (sectionPoint (s := 1) hd hc) a := by
  rw [b.symbolGerm_eq hd hc, b.curveMap_residue]

theorem symbolPoint_residue {C : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1)
    (a : K (X.residueField (sectionPoint (s := 1) hd hc).val) (n + 1)) :
    b.symbolPoint hd (milnorResidue (immediate_of_coheight
        (sectionPoint (s := 1) hd hc).property.2 hd (sectionPoint (s := 1) hd hc).property.1) n a) =
      residue hd (sectionPoint (s := 1) hd hc) F (r + 1)
        (b.curve (sectionPoint (s := 1) hd hc) a) := by
  rw [symbolPoint, AddMonoidHom.comp_apply, b.symbolGerm_residue, b.germBoundary_curveAt]

end LowerSymbols

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
