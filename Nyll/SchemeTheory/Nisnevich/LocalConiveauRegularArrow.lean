/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularPoint

/-! # Compatibility of the point symbol along all regular arrows -/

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

omit [IsNoetherian X] in
theorem exists_regularSection_eq (y : Stratum x (r + 1))
    (hv : IsDiscreteValuationRing (closureStalk (immediate_of_coheight y.property.2 hd
      y.property.1))) :
    ∃ C : Ideal (X.presheaf.stalk x), ∃ hc : RegularSection C 1,
      sectionPoint (s := 1) hd hc = y := by
  obtain ⟨y, hy, hy'⟩ := y
  obtain ⟨p, rfl⟩ := exists_fromSpecStalk_eq hy
  have : IsDiscreteValuationRing
      ((integralComponentAt (X.fromSpecStalk x p)).subscheme.presheaf.stalk
        (fromSpecStalkClosurePoint x p)) := hv
  have hq : IsDiscreteValuationRing ((R) ⧸ p.asIdeal) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (quotStalkEquivClosureStalk x p).symm
  obtain ⟨ha, hb⟩ := ((isDiscreteValuationRing_tfae ((R) ⧸ p.asIdeal)).out 1 3).mp
    (show ∃ _ : IsDomain ((R) ⧸ p.asIdeal), IsDiscreteValuationRing ((R) ⧸ p.asIdeal)
      from ⟨inferInstance, hq⟩)
  exact ⟨p.asIdeal, ⟨ha, hb.trans Nat.cast_one.symm⟩, rfl⟩

theorem curveAt_regular (y : Stratum x (r + 1))
    (hv : IsDiscreteValuationRing (closureStalk (immediate_of_coheight y.property.2 hd
      y.property.1))) (a : K (X.residueField y.val) (n + 1)) :
    b.curveAt hd y a =
      b.symbolGerm hd
        (milnorResidue (immediate_of_coheight y.property.2 hd y.property.1) n a) := by
  obtain ⟨C, hc, rfl⟩ := exists_regularSection_eq hd y hv
  exact (b.symbolGerm_residue hd hc a).symm

theorem residue_symbol_of_regular (y : Stratum x (r + 1))
    (hv : IsDiscreteValuationRing (closureStalk (immediate_of_coheight y.property.2 hd
      y.property.1))) (a : K (X.residueField y.val) (n + 1)) :
    residue hd y F (r + 1) (b.curve y a) =
      b.symbolPoint hd
        (milnorResidue (immediate_of_coheight y.property.2 hd y.property.1) n a) := by
  obtain ⟨C, hc, rfl⟩ := exists_regularSection_eq hd y hv
  exact (b.symbolPoint_residue hd hc a).symm

end LowerSymbols

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
