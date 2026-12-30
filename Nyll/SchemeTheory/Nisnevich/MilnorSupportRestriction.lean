/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportAffine
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportChart
public import Nyll.SchemeTheory.Nisnevich.LocalVanishing

/-! # Restriction to a pointed étale chart

Positive-degree cohomology vanishes after restriction to a chart.
Degree-zero Milnor sections are represented on a chart by classes
over its (possibly non-henselian) discrete valuation ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

namespace Chart

variable (C : Chart R) (p : Spec (.of R) ⟶ X) [Etale p]

/-- The structural map of the test object above the given test spectrum. -/
abbrev structureMap := Spec.map (CommRingCat.ofHom C.f) ≫ p

instance etale_structureMap : Etale (C.structureMap p) := by
  unfold structureMap
  infer_instance

/-- A pointed local chart as an arrow in the Nisnevich site. -/
def over : Etale.mk (C.structureMap p) ⟶ Etale.mk p :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom C.f)) rfl

theorem exists_factor {V : X.Etale} (g : V ⟶ Etale.mk p)
    (x : Spec (.of (ResidueField R)) ⟶ V.left)
    (hx : x ≫ g.left = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ (D : Chart R) (i : Etale.mk (D.structureMap p) ⟶ V), i ≫ g = D.over p := by
  have : Etale g.left := by
    have : Etale (g.left ≫ (Etale.mk p).hom) := by
      rw [MorphismProperty.Over.w g]
      infer_instance
    exact Etale.of_comp _ (Etale.mk p).hom
  obtain ⟨D, j, _, hj⟩ := exists_chart g.left x hx
  have he : j ≫ V.hom = D.structureMap p := by
    rw [← MorphismProperty.Over.w g, ← Category.assoc, hj]
    rfl
  exact ⟨D, MorphismProperty.Over.homMk j he, MorphismProperty.Over.Hom.ext hj⟩

theorem exists_in_cover (A : Sieve (Etale.mk p)) (hA : A ∈ X.smallNisnevichTopology _) :
    ∃ D : Chart R, A (D.over p) := by
  obtain ⟨V, g, hg, x, hx⟩ := hA (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  obtain ⟨D, i, he⟩ := exists_factor p g x hx
  exact ⟨D, he ▸ A.downward_closed hg i⟩

theorem exists_zero_restriction {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (n : ℕ) (a : cohomology (Etale.mk p) F (n + 1)) :
    ∃ D : Chart R, res F (D.over p) (n + 1) a = 0 := by
  obtain ⟨V, g, x, hx, h⟩ := cohomology_locally_zero
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) n a
  obtain ⟨D, i, he⟩ := exists_factor p g x hx
  exact ⟨D, by rw [← he, ← res_comp, h, map_zero]⟩

variable (n : ℕ)

local notation "P" => milnorSections n (underlying X)
local notation "F" => absolute (symbolsFunctor n) X

theorem exists_affine_restriction (s : (F).obj.obj (op (Etale.mk p))) :
    ∃ (D : Chart R) (b : K D.S n),
      (F).obj.map (D.over p).op s = affineClass (D.structureMap p) n b := by
  let J := X.smallNisnevichTopology
  let t := toSheafify J (P)
  have hs : Presheaf.imageSieve t (U := Etale.mk p) s ∈ J (Etale.mk p) :=
    Presheaf.imageSieve_mem J t s
  obtain ⟨D, a, ha⟩ := exists_in_cover p _ hs
  obtain ⟨b, hb⟩ := (rawClass (D.structureMap p) n).surjective a
  exact ⟨D, b, ha.symm.trans (congrArg (t.app _) hb.symm)⟩

end Chart

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
