/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedKernel
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormClosed
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenExact

/-! # From the two-step residue identity to purity

The algebraic input concerns compositions of the two explicit Milnor
residues on local rings of pointed étale neighbourhoods. It enters only
in injectivity. The Čech representatives give surjectivity independently.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal
attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

namespace Weighted

/-- Vanishing of the sum of iterated residues on every pointed étale chart at `x`. -/
def VanishingDoubleResidues (x : X) (n : ℕ) : Prop :=
  ∀ (P : X.Etale) (_ : IsIntegral P.left) (_ : IsNoetherian P.left) (_ : IsNormal P.left)
    (y : P.left) (_ : IsRegularLocalRing (P.left.presheaf.stalk y))
    (_ : PointExcision (schemeMap P) x y) (h : ringKrullDim (P.left.presheaf.stalk y) = 2)
    (a : K (FractionRing (P.left.presheaf.stalk y)) (n + 2)),
      Gersten.boundary h n (Gersten.residues (P.left.presheaf.stalk y) n a) = 0

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    [IsRegularLocalRing (X.presheaf.stalk x)] (h : VanishingDoubleResidues x n)

local notation "R" => X.presheaf.stalk x
local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X

include h in
theorem VanishingDoubleResidues.base (a : K (FractionRing (X.presheaf.stalk x)) (n + 2)) :
    Gersten.boundary (dim_two_iff.mpr hd) n (Gersten.residues (R) n a) = 0 := by
  have c : PointExcision (𝟙 X) x x := by
    refine ⟨rfl, ⊤, trivial, uniqueFieldLifts_of_open _ ?_⟩
    exact fun z _ => ⟨z, rfl⟩
  exact h (Etale.mk (𝟙 X)) (inferInstanceAs (IsIntegral X)) (inferInstanceAs (IsNoetherian X))
    (inferInstanceAs (IsNormal X)) x (inferInstanceAs (IsRegularLocalRing (R))) c
    (dim_two_iff.mpr hd) a

include h in
theorem flagPoint_injective (a : ParameterFlag (X.presheaf.stalk x)) :
    Function.Injective (flagPoint hd a n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨P, _, hI, hN, hO, y, hr, c, he⟩ := (flagPoint_eq_zero_iff hd a b).mp hb
  obtain rfl : x = schemeMap P y := c.over.symm
  let d := stalk_dimension_two (schemeMap P) y (dim_two_iff.mpr hd)
  let f := pullFlag (schemeMap P) y (dim_two_iff.mpr hd) a
  have inj := (Gersten.flagClass_bijective f d n (Gersten.boundary d n)
    (h P hI hN hO y hr c d) (Gersten.boundary_single_parameterFlag d f)).injective
  apply (map_bijective n _ (residue_bijective_of_unique (schemeMap P) c.over c.unique)).injective
  rw [map_zero]
  exact inj (he.trans (map_zero (Gersten.flagClass f n)).symm)

include h in
theorem flagPoint_bijective (a : ParameterFlag (X.presheaf.stalk x)) :
    Function.Bijective (flagPoint hd a n) :=
  ⟨flagPoint_injective hd h a, flagPoint_surjective hd a n⟩

/-- Purity at a regular codimension-two point from the iterated residue identity. -/
def pointEquiv : PointH (M n) x 2 ≃+ K (X.residueField x) n :=
  let a := (nonempty_parameterFlag (dim_two_iff.mpr hd)).some
  (AddEquiv.ofBijective _ (flagPoint_bijective hd h a)).symm

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
