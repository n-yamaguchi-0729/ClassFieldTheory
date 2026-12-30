/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenEtaleSection

/-! # Lifting and transporting the coefficient of a regular flag

Every Milnor class of the closed point lifts on some flag chart. The
evaluation of the coefficient at the closed point and the generic
symbol on the overlap both commute with pointed étale pullback.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ}

namespace FlagChart

variable {x : X} {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)

theorem residue_germ (z : K Γ(X, c.U) n) :
    RingMilnor.map (IsLocalRing.residue (X.presheaf.stalk x)) n
      (RingMilnor.map (X.presheaf.germ c.U x c.h).hom n z) =
    RingMilnor.map (X.evaluation c.U x c.h).hom n z := by
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp]
  rfl

attribute [local instance] IsNormal.stalk_normal

theorem class_weightedSymbol [IsNormal X] [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [DecidableEq (Branch x)] (z : K Γ(X, c.U) n) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    let : Nonempty c.overlap := c.overlap_nonempty
    QuotientAddGroup.mk (Weighted.stalkDivisorEquiv x n
      (DirectSum.of (fun p : Branch x => K (X.residueField p.val) (n + 1))
        (heightOnePrimeEquivCoheightOneGenerization x a.branch)
        (stalkResidue (pointOfHeightOnePrime a.branch) (n + 1)
          (RingMilnor.map (algebraMap Γ(X, c.overlap) X.functionField) (n + 2)
            (c.weightedSymbol z))))) =
      Gersten.flagClass a n (RingMilnor.map (X.evaluation c.U x c.h).hom n z) := by
  intro hv hn
  rw [c.weightedSymbol_eq, Weighted.class_flagSymbol, c.residue_germ]

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} [Etale f] {y : Y}
    {a : ParameterFlag (X.presheaf.stalk (f y))} (c : FlagChart (f y) a)
    (e : PointExcision f (f y) y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 2)

theorem residue_pull (z : K Γ(X, c.U) n) :
    RingMilnor.map (Y.evaluation (c.pull e hd).U y (c.pull e hd).h).hom n
      (RingMilnor.map (f.app c.U).hom n z) =
    RingMilnor.map (f.residueFieldMap y).hom n
      (RingMilnor.map (X.evaluation c.U (f y) c.h).hom n z) := by
  erw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
    ← RingMilnor.map_comp]
  exact congrArg (fun g => RingMilnor.map g n z)
    (RingHom.ext fun r => (Scheme.evaluation_naturality_apply f y c.h r).symm)

end FlagChart

namespace Weighted

theorem exists_chart_of_residue [NoetherianSpace X] (x : X)
    (a : ParameterFlag (X.presheaf.stalk x)) (z : K (X.residueField x) n) :
    ∃ (c : FlagChart x a) (w : K Γ(X, c.U) n),
      RingMilnor.map (X.evaluation c.U x c.h).hom n w = z := by
  obtain ⟨b, hb⟩ := map_surjective_of_localHom (IsLocalRing.residue (X.presheaf.stalk x))
    IsLocalRing.residue_surjective n z
  obtain ⟨c, w, hw⟩ := exists_weightedFlagChart x a b
  exact ⟨c, w, by rw [← c.residue_germ, hw, hb]⟩

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
