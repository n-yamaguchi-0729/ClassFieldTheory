/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLowerThree
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauCokernel

/-! # Gersten presentation from the two preceding degrees

When both lower groups admit residue-field coordinates and the symbols
are compatible on singular arrows as well, the relations in punctured
cohomology are exactly the sums of geometric Milnor residues. This
applies to weight three in codimension three on a Nagata scheme.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

open Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

/-- One term of the residue complex in the local scheme. -/
abbrev SymbolTerms (x : X) (r n : ℕ) := ⨁ y : Stratum x r, K (X.residueField y.val) n

variable [IsNoetherian X]

namespace LowerSymbols

variable (b : LowerSymbols F x r n)

/-- Compatibility of the two preceding symbols on all incident pairs. -/
def Compatible : Prop :=
  ∀ (z : Stratum x r) (y : Stratum x (r + 1)) (h : z.val ⤳ y.val)
    (a : K (X.residueField z.val) (n + 2)),
    residue y.property.2 ⟨z.val, h, z.property.2⟩ F r (b.surface z a) =
      b.curve y (milnorResidue (immediate_of_coheight z.property.2 y.property.2 h) (n + 1) a)

/-- Purity and residue compatibility in the preceding two codimensions. -/
structure Complete : Prop where
  /-- Purity one step below the given point. -/
  curve (y : Stratum x (r + 1)) : Function.Bijective (b.curve y)
  /-- Purity two steps below the given point. -/
  surface (z : Stratum x r) : Function.Bijective (b.surface z)
  /-- Both regular and singular point closures are allowed. -/
  compatible : b.Compatible

variable {b} (e : b.Complete)

namespace Complete

/-- Residue-field coordinates in codimension `r + 1`. -/
def curves : SymbolTerms x (r + 1) (n + 1) ≃+ Terms F x (r + 1) (r + 1) :=
  DFinsupp.mapRange.addEquiv fun y => AddEquiv.ofBijective (b.curve y) (e.curve y)

/-- Residue-field coordinates in codimension `r`. -/
def surfaces : SymbolTerms x r (n + 2) ≃+ Terms F x r r :=
  DFinsupp.mapRange.addEquiv fun z => AddEquiv.ofBijective (b.surface z) (e.surface z)

/-- The coniveau boundary in residue-field coordinates. -/
def boundary : SymbolTerms x r (n + 2) →+ SymbolTerms x (r + 1) (n + 1) :=
  e.curves.symm.toAddMonoidHom.comp
    ((termBoundary F x r r).comp e.surfaces.toAddMonoidHom)

theorem curves_boundary (a : SymbolTerms x r (n + 2)) :
    e.curves (e.boundary a) = termBoundary F x r r (e.surfaces a) :=
  e.curves.apply_symm_apply _

open Classical in
theorem surfaces_of (z : Stratum x r) (a : K (X.residueField z.val) (n + 2)) :
    e.surfaces (DirectSum.of (fun w : Stratum x r => K (X.residueField w.val) (n + 2)) z a) =
      DirectSum.of (fun w : Stratum x r => PointH F w.val r) z (b.surface z a) :=
  DFinsupp.mapRange_single (f := fun w => b.surface w) (hf := fun w => map_zero (b.surface w))

open Classical in
theorem boundary_of (z : Stratum x r) (y : Stratum x (r + 1)) (h : z.val ⤳ y.val)
    (a : K (X.residueField z.val) (n + 2)) :
    e.boundary (DirectSum.of (fun w : Stratum x r => K (X.residueField w.val) (n + 2)) z a) y =
      milnorResidue (immediate_of_coheight z.property.2 y.property.2 h) (n + 1) a := by
  apply (e.curve y).injective
  have he := congrArg (fun t : Terms F x (r + 1) (r + 1) => t y)
    (e.curves_boundary
      (DirectSum.of (fun w : Stratum x r => K (X.residueField w.val) (n + 2)) z a))
  rw [e.surfaces_of] at he
  exact he.trans ((termBoundary_of_specializes z y h _).trans (e.compatible z y h a))

open Classical in
theorem boundary_of_not_specializes (z : Stratum x r) (y : Stratum x (r + 1))
    (h : ¬ z.val ⤳ y.val) (a : K (X.residueField z.val) (n + 2)) :
    e.boundary (DirectSum.of (fun w : Stratum x r => K (X.residueField w.val) (n + 2)) z a) y =
      0 := by
  apply (e.curve y).injective
  rw [map_zero]
  have he := congrArg (fun t : Terms F x (r + 1) (r + 1) => t y)
    (e.curves_boundary
      (DirectSum.of (fun w : Stratum x r => K (X.residueField w.val) (n + 2)) z a))
  rw [e.surfaces_of] at he
  exact he.trans (termBoundary_of_not_specializes z y h _)

theorem range_boundary :
    e.boundary.range.map e.curves.toAddMonoidHom = (termBoundary F x r r).range := by
  ext a
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨e.surfaces u, (e.curves_boundary u).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨u, rfl⟩ := e.surfaces.surjective a
    exact ⟨e.boundary u, ⟨u, rfl⟩, e.curves_boundary u⟩

/-- The punctured cohomology as a quotient by the geometric Milnor residues. -/
def germEquiv (hd : coheight x = ((r + 2 : ℕ) : ℕ∞)) :
    (SymbolTerms x (r + 1) (n + 1) ⧸ e.boundary.range) ≃+ Germ F x (r + 1) :=
  (QuotientAddGroup.congr _ _ e.curves e.range_boundary).trans (cokernelEquiv hd le_rfl F)

theorem germEquiv_mk (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
    (a : SymbolTerms x (r + 1) (n + 1)) :
    e.germEquiv hd (QuotientAddGroup.mk a) = termsToGerm hd F (r + 1) (e.curves a) := rfl

end Complete

end LowerSymbols

variable [IsIntegral X] [IsNormal X] [IsRegularLocalRing (X.presheaf.stalk x)]

theorem lowerThree_compatible (hX : IsNagataScheme X) : (lowerThree x 0).Compatible := by
  intro z y h a
  have := stalk_regular_of_specializes y.property.1
  exact Puncture.Weighted.residue_symbolPoint (n := 1) y.property.2
    ⟨z.val, h, z.property.2⟩ (.inr ⟨hX, le_rfl⟩) a

/-- In weight three, no assumptions on the lower symbol maps are needed. -/
theorem lowerThree_complete (hX : IsNagataScheme X) : (lowerThree x 0).Complete :=
  ⟨lowerThree_curve_bijective hX, lowerThree_surface_bijective 0, lowerThree_compatible hX⟩

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
