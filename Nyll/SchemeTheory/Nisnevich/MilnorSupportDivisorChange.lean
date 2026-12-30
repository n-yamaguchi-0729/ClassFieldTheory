/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BinaryCechCoefficients
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorResidue

/-! # Relative residues under a change of modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support TopologicalSpace Order RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G)
    {I J : X.IdealSheafData} {d n : ℕ}

theorem codimOneSection_natural {x : X} (h : x ∈ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    pointMap t x 1 (codimOneSection F x h s) =
      codimOneSection G x h (t.hom.app _ s) := by
  rw [codimOneSection, codimOneSection, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, pointMap_class]
  exact congrArg (pointClass G x h 1) (relMap_relSectionBoundary t inf_le_left s)

variable [IsIntegral X] [NoetherianSpace X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem codimOneBoundary_natural (a : PointH F (genericPoint X) 0) :
    pointMap t x 1 (codimOneBoundary F x a) =
      codimOneBoundary G x (pointMap t (genericPoint X) 0 a) := by
  obtain ⟨U, h, s, rfl⟩ := exists_puncturedSection x a
  rw [codimOneBoundary_section x h, genericSection_natural, codimOneBoundary_section x h,
    codimOneSection_natural]

namespace MilnorSupport

variable (i : I ≤ J) (hi : genericPoint X ∉ I.support) (hj : genericPoint X ∉ J.support)

/-- The change of modulus on the local quotient of rational symbols. -/
def modulusSymbolChange (d : ℕ) :
    (K X.functionField d ⧸ stalkCongruence I x d) →+
      (K X.functionField d ⧸ stalkCongruence J x d) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) fun _ ha =>
    fractionCongruence_mono _ d (IdealSheafData.stalkIdeal_mono i x) ha

omit [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)] in
theorem modulusSymbolChange_apply (a : K X.functionField d) :
    modulusSymbolChange x i d (modulusSymbol I x d a) = modulusSymbol J x d a := rfl

theorem codimOneRelative_natural (a : K X.functionField d) :
    pointMap (relax (symbolsFunctor d) i) x 1 (codimOneRelative I hi x d a) =
      codimOneRelative J hj x d a := by
  change pointMap _ x 1 (codimOneBoundary _ x ((milnorGenericRelativeEquiv I hi d).symm a)) = _
  rw [codimOneBoundary_natural, pointMap_relax_milnorGenericRelativeEquiv_symm i hi hj]
  rfl

variable [IsLocallyNoetherian X] [IsNormal X] (hx : x ∈ I.support) (hy : x ∈ J.support)

theorem codimOneRelativeEquiv_natural (hn : 0 < d)
    (a : PointH (relative (symbolsFunctor d) I) x 1) :
    modulusSymbolChange x i d (codimOneRelativeEquiv I hi x hx hn a) =
      codimOneRelativeEquiv J hj x hy hn (pointMap (relax (symbolsFunctor d) i) x 1 a) := by
  obtain ⟨b, rfl⟩ := codimOneRelative_surjective I hi x hx d a
  rw [codimOneRelative_natural x i hi hj, codimOneRelativeEquiv_apply,
    codimOneRelativeEquiv_apply]
  rfl

include hi hj hy in
theorem codimOne_relax_surjective (d : ℕ) :
    Function.Surjective (pointMap (relax (symbolsFunctor d) i) x 1) := by
  intro a
  obtain ⟨b, rfl⟩ := codimOneRelative_surjective J hj x hy d a
  exact ⟨_, codimOneRelative_natural x i hi hj b⟩

end MilnorSupport

end AlgebraicGeometry.Scheme.Nisnevich
