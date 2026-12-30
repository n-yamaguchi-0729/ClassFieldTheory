/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedCohomology
public import Nyll.SchemeTheory.Nisnevich.PuncturedDimension
public import Nyll.SchemeTheory.Nisnevich.ConiveauCoefficients

/-! # Local coniveau presentation on a punctured spectrum

Equations (8) and (9) of Kerz, *Ideles in higher dimension*, for an
arbitrary abelian sheaf on the small Nisnevich site of a Noetherian
henselian local ring. The local terms on the punctured spectrum are
taken on its own site. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable (R : Type u) [CommRing R]

local notation "X" => Spec (CommRingCat.of R)

variable [HenselianLocalRing R] [IsNoetherianRing R] {n : ℕ}

local instance punctured_noetherian : IsNoetherian (puncturedSpectrum R) := by
  have : NoetherianSpace (puncturedSpectrum R) :=
    (puncturedSpectrumInclusion R).isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace (puncturedSpectrum R) := isCompact_univ_iff.mp (NoetherianSpace.isCompact _)
  exact IsNoetherian.mk

local notation "Y" => puncturedSpectrum R
local notation "ρ" => openRestriction (puncturedSpectrumOpen R)

variable (hd : ringKrullDim R ≤ ((n + 2 : ℕ) : WithBot ℕ∞))

include hd in
/-- Presentation of the top local cohomology at the closed point. -/
def henselianConiveauEquiv (F : Sheaf (X).smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    ((⨁ x : closedPoints (Y), PointH ((ρ).obj F) x.val (n + 1)) ⧸
      (coniveauDifferential ((ρ).obj F) n).range) ≃+
        PointH F (closedPointOfLocal R).val (n + 2) :=
  (coniveauEquiv (topologicalKrullDim_punctured R hd) ((ρ).obj F)).trans
    (henselianPunctureEquiv (closedPointOfLocal R)
        (punctured_singleton_local R).symm (Iso.refl _) F n)

theorem henselianConiveauEquiv_mk
    (F : Sheaf (X).smallNisnevichTopology AddCommGrpCat.{u + 1})
    (a : ⨁ x : closedPoints (Y), PointH ((ρ).obj F) x.val (n + 1)) :
    henselianConiveauEquiv R hd F (QuotientAddGroup.mk a) =
      henselianPunctureEquiv (closedPointOfLocal R)
        (punctured_singleton_local R).symm (Iso.refl _) F n
        (localToGlobal ((ρ).obj F) (n + 1) a) :=
  congrArg (henselianPunctureEquiv (closedPointOfLocal R)
    (punctured_singleton_local R).symm (Iso.refl _) F n)
    (coniveauEquiv_mk (topologicalKrullDim_punctured R hd) ((ρ).obj F) a)

theorem henselianConiveauEquiv_natural
    {F G : Sheaf (X).smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G)
    (a : (⨁ x : closedPoints (Y), PointH ((ρ).obj F) x.val (n + 1)) ⧸
      (coniveauDifferential ((ρ).obj F) n).range) :
    pointMap t (closedPointOfLocal R).val (n + 2) (henselianConiveauEquiv R hd F a) =
      henselianConiveauEquiv R hd G (coniveauMap ((ρ).map t) n a) := by
  unfold henselianConiveauEquiv
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, henselianPunctureEquiv_natural,
    coniveauEquiv_natural]

end AlgebraicGeometry.Scheme.Nisnevich
