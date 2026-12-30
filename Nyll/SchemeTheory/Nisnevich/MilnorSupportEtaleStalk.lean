/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Nyll.SchemeTheory.RingTheory.Etale.UnramifiedDedekind
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Tame residues at points and their restriction to étale charts -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] (y : Y)

theorem map_maximalIdeal_of_etale :
    (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y) := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let := (f.stalkMap y).hom.toAlgebra
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f y
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  exact Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)

variable [IsIntegral X] [IsIntegral Y]

theorem denseRange_of_etale : DenseRange f :=
  f.isOpenMap.denseRange_of_isPreirreducibleSpace f

theorem dvr_of_etale [IsDiscreteValuationRing (X.presheaf.stalk (f y))] :
    IsDiscreteValuationRing (Y.presheaf.stalk y) := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let := (f.stalkMap y).hom.toAlgebra
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f y
  have : Module.Flat R S := Flat.stalkMap f y
  have : IsDedekindDomain S := IsDedekindDomain.of_essFiniteType_formallyUnramified R S
  have hn : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq, ← map_maximalIdeal_of_etale f y]
    exact Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field R)
  exact ((IsDiscreteValuationRing.TFAE S hn).out 3 1).mp (inferInstance : IsDedekindDomain S)

variable (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] (n : ℕ)

/-- Tame residue on the function field at a point with DVR local ring. -/
def stalkResidue : K X.functionField (n + 1) →+ K (X.residueField x) n :=
  tameResidue (X.presheaf.stalk x) X.functionField n

theorem stalkResidue_surjective : Function.Surjective (stalkResidue x n) :=
  tameResidue_surjective (X.presheaf.stalk x) X.functionField n

theorem stalkResidue_eq_zero_iff (a : K X.functionField (n + 1)) :
    stalkResidue x n a = 0 ↔ ∃ b : K (X.presheaf.stalk x) (n + 1),
      RingMilnor.map (algebraMap (X.presheaf.stalk x) X.functionField) (n + 1) b = a :=
  exact_tameResidue (X.presheaf.stalk x) X.functionField n a

theorem stalkResidue_pullback
    [IsDiscreteValuationRing (X.presheaf.stalk (f y))]
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] (a : K X.functionField (n + 1)) :
    stalkResidue y n (RingMilnor.map (f.denseFieldMap (denseRange_of_etale f)) (n + 1) a) =
      RingMilnor.map (f.residueFieldMap y).hom n (stalkResidue (f y) n a) :=
  DFunLike.congr_fun (tameResidue_naturality_of_unramified
    (f.stalkMap y).hom (f.denseFieldMap (denseRange_of_etale f))
    (f.functionFieldMap_algebraMap_stalk _ y) (map_maximalIdeal_of_etale f y) n) a

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
