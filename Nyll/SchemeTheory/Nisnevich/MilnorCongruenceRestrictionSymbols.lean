/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionSequence
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresentation

/-! # Congruence symbols on the interior of the modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

variable {X : Scheme.{u}} {n : ℕ} (I : X.IdealSheafData) (hn : 0 < n)

local notation "F" => milnorSections n (underlying X)
local notation "G" => milnorCongruenceSections I n
local notation "J" => X.smallNisnevichTopology

/-- The relative section represented by a sum of congruence symbols. -/
def milnorCongruenceClass (hn : 0 < n) (V : X.Etale) (a : K Γ(V.left, ⊤) n)
    (ha : a ∈ congruence (closedSectionIdeal I V) n) :
    (relative (symbolsFunctor n) I).obj.obj (op V) :=
  ((milnorCongruenceIsoRelative I hn).hom.hom.app (op V))
    ((toSheafify (J) (G)).app (op V) ⟨ULift.up a, ha⟩)

/-- The relative section maps to the class of the same sum of symbols. -/
theorem milnorCongruenceClass_ι (V : X.Etale) (a : K Γ(V.left, ⊤) n)
    (ha : a ∈ congruence (closedSectionIdeal I V) n) :
    ((kernel.ι (reduce (symbolsFunctor n) I)).hom.app (op V)) (milnorCongruenceClass I hn V a ha) =
      (toSheafify (J) (F)).app (op V) (ULift.up a) := by
  let b : (G).obj (op V) := ⟨ULift.up a, ha⟩
  let e := milnorCongruenceIsoRelative_ι I hn
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun f => f.hom) e) (op V)) ((toSheafify (J) (G)).app _ b)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (toSheafify_naturality (J) (milnorCongruenceInclusion I n)) (op V)) b).symm

variable (P : X.Etale) (h : I.comap P.hom = ⊤)

local notation "V'" V:max => Functor.obj (smallEtaleCompose P.hom) V

theorem restrictAbsoluteIso_class (n : ℕ) (V : P.left.Etale)
    (b : (milnorSections n (underlying X)).obj (op (V' V))) :
    ((restrictAbsoluteIso P (symbolsFunctor n)).hom.hom.app (op V))
      ((toSheafify (J) (milnorSections n (underlying X))).app (op (V' V)) b) =
      (toSheafify P.left.smallNisnevichTopology (milnorSections n (underlying P.left))).app
        (op V) b := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (restrictSheafification_toSheafify P (milnorSections n (underlying X))) (op V)) b

/-- On a disjoint test scheme congruence classes are ordinary Milnor
sections, with the identical representing symbols. -/
theorem interiorMilnorIso_class (V : P.left.Etale) (a : K Γ(V.left, ⊤) n)
    (ha : a ∈ congruence (closedSectionIdeal I (V' V)) n) :
    ((interiorMilnorIso P n I h).hom.hom.app (op V))
      (milnorCongruenceClass I hn (V' V) a ha) =
        (toSheafify P.left.smallNisnevichTopology (milnorSections n (underlying P.left))).app
          (op V) (ULift.up a) := by
  rw [interiorMilnorIso_hom]
  exact (congrArg ((restrictAbsoluteIso P (symbolsFunctor n)).hom.hom.app (op V))
    (milnorCongruenceClass_ι I hn (V' V) a ha)).trans
      (restrictAbsoluteIso_class P n V (ULift.up a))

end AlgebraicGeometry.Scheme.Nisnevich
