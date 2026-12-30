/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ProjectivePush
public import Nyll.SchemeTheory.FiniteEtale.AmpleSection
import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.ProjectiveDivisorReduction

/-! # Lefschetz theorems for zero-cycles on smooth projective varieties -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p)
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    [Smooth ((zeroScheme X L s).subschemeι ≫ p)]

local notation "j" => Scheme.IdealSheafData.subschemeι (zeroScheme X L s)

include hp hL in
/-- In dimension at least two every class of degree zero comes from the
smooth zero scheme of a section of an ample line bundle. -/
theorem pushZero_surjective_zeroScheme_of_isAmple (hd : 2 ≤ topologicalKrullDim X) :
    Function.Surjective (ChowZero.pushZero (j ≫ p) p j rfl) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have := geometricallyConnected_zeroScheme_of_smooth_of_isAmple p L hL hd s
  have := Smooth.geometricallyIntegral_of_geometricallyConnected (j ≫ p)
  have : IsIntegral (zeroScheme X L s).subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ p)
  have hpr :=
    Stacks.SectionsVanishingOnSubscheme.isProjectiveMorphism_comp_of_isClosedImmersion j hp
  apply pushZero_surjective_of_connected_pullbacks (j ≫ p) hpr p hp j rfl
  intro V g _ _ _
  exact connectedSpace_pullback_zeroScheme_of_finite_etale p L hL hd s g

include hp hL in
/-- In dimension at least three the degree-zero class on a smooth ample
section is unique. For a smooth projective threefold this identifies the
degree-zero Chow group with that of its smooth ample surface section. -/
theorem pushZero_bijective_zeroScheme_of_isAmple (hd : 3 ≤ topologicalKrullDim X) :
    Function.Bijective (ChowZero.pushZero (j ≫ p) p j rfl) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have := geometricallyConnected_zeroScheme_of_smooth_of_isAmple p L hL
    (le_trans (by norm_num) hd) s
  have := Smooth.geometricallyIntegral_of_geometricallyConnected (j ≫ p)
  have : IsIntegral (zeroScheme X L s).subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ p)
  have hpr :=
    Stacks.SectionsVanishingOnSubscheme.isProjectiveMorphism_comp_of_isClosedImmersion j hp
  have := FiniteEtale.isEquivalence_pullback_zeroScheme_of_smooth p L hL hd s
  exact pushZero_bijective_of_pullback_isEquivalence (j ≫ p) hpr p hp j rfl

/-- The Lefschetz isomorphism on degree-zero zero-cycles, given by proper
pushforward along the inclusion of the section. -/
def pushZeroEquivOfIsAmple (hd : 3 ≤ topologicalKrullDim X) :
    (ChowZero.degree (j ≫ p)).ker ≃+ (ChowZero.degree p).ker :=
  AddEquiv.ofBijective (ChowZero.pushZero (j ≫ p) p j rfl)
    (pushZero_bijective_zeroScheme_of_isAmple p hp L hL s hd)

/-- The underlying class is the usual pushforward on the full Chow group. -/
theorem pushZeroEquivOfIsAmple_val (hd : 3 ≤ topologicalKrullDim X)
    (a : (ChowZero.degree (j ≫ p)).ker) :
    (pushZeroEquivOfIsAmple p hp L hL s hd a).val =
      ChowZero.push (j ≫ p) p j rfl a.val := rfl

end HigherDimensionalClassFieldTheory
