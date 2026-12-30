/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportExcision
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality

/-! # The kernel of the Milnor connecting map

An integral sheaf section on a discrete valuation ring becomes a raw
integral class on a pointed chart. Unramified naturality of the tame
residue then detects its vanishing on the original field.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : Spec (.of R) ⟶ X) [Etale p] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (n : ℕ)

local notation "G" => absolute (symbolsFunctor (n + 1)) X

theorem restrict_integral (a : K R (n + 1)) :
    (G).obj.map (puncture p F).op (affineClass p (n + 1) a) =
      affineClass (atFraction p F) (n + 1) (RingMilnor.map (algebraMap R F) (n + 1) a) :=
  affineClass_natural _ _ _ _ _ rfl _

namespace Chart

variable (C : Chart R)

theorem residue_map_bijective :
    Function.Bijective (RingMilnor.map (ResidueField.map C.f) n) :=
  map_bijective n _ ⟨(ResidueField.map C.f).injective, C.residue_surjective⟩

theorem tame_fractionMap (x : K F (n + 1)) :
    tameResidue C.S (FractionRing C.S) n (RingMilnor.map (C.fractionMap F) (n + 1) x) =
      RingMilnor.map (ResidueField.map C.f) n (tameResidue R F n x) :=
  DFunLike.congr_fun (tameResidue_naturality_of_unramified C.f (C.fractionMap F)
    (C.fractionMap_apply F) C.maximalIdeal_map n) x

theorem restrict_rational (x : K F (n + 1)) :
    (G).obj.map (C.fractionOver p F).op (affineClass (atFraction p F) (n + 1) x) =
      affineClass (atFraction (C.structureMap p) (FractionRing C.S)) (n + 1)
        (RingMilnor.map (C.fractionMap F) (n + 1) x) :=
  affineClass_natural _ _ _ _ _ rfl _

end Chart

/-- Every rational Milnor class represented by an integral sheaf
section has zero tame residue, even over a non-henselian DVR. -/
theorem tameResidue_eq_zero_of_section (s : (G).obj.obj (op (Etale.mk p)))
    (x : K F (n + 1))
    (hx : (G).obj.map (puncture p F).op s = affineClass (atFraction p F) (n + 1) x) :
    tameResidue R F n x = 0 := by
  obtain ⟨C, b, hb⟩ := Chart.exists_affine_restriction p (n + 1) s
  have hr := congrArg (fun r => (G).obj.map r.op s) (C.fractionOver_puncture p F)
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hx, hb,
    Chart.restrict_rational, restrict_integral] at hr
  have he := (affineClass_bijective_of_field (n + 1)
    (atFraction (C.structureMap p) (FractionRing C.S))).injective hr
  apply (C.residue_map_bijective n).injective
  rw [map_zero, ← C.tame_fractionMap F n, he, tameResidue_map]

/-- Connect a rational Milnor class to degree one supported at the closed point. -/
def sectionBoundary : K F (n + 1) →+ supported (puncture p F) (G) 1 :=
  (supportSectionBoundary (G) (puncture p F)).comp (affineClass (atFraction p F) (n + 1))

theorem sectionBoundary_eq_zero_iff (x : K F (n + 1)) :
    sectionBoundary p F n x = 0 ↔ tameResidue R F n x = 0 := by
  rw [sectionBoundary, AddMonoidHom.comp_apply, supportSectionBoundary_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact tameResidue_eq_zero_of_section p F n s x hs
  · intro h
    obtain ⟨b, rfl⟩ := (exact_tameResidue R F n x).mp h
    exact ⟨affineClass p (n + 1) b, restrict_integral p F n b⟩

theorem sectionBoundary_ker :
    (sectionBoundary p F n).ker = (RingMilnor.map (algebraMap R F) (n + 1)).range := by
  rw [← tameResidue_ker R F n]
  exact AddSubgroup.ext (sectionBoundary_eq_zero_iff p F n)

theorem Chart.sectionBoundary_fractionMap (C : Chart R) (x : K F (n + 1)) :
    sectionBoundary (C.structureMap p) (FractionRing C.S) n
        (RingMilnor.map (C.fractionMap F) (n + 1) x) =
      supportMap (G) (puncture (C.structureMap p) (FractionRing C.S)) (puncture p F)
        (C.fractionOver p F) (C.over p) (C.fractionOver_puncture p F) 1
        (sectionBoundary p F n x) := by
  rw [sectionBoundary, AddMonoidHom.comp_apply, ← C.restrict_rational p F n,
    supportSectionBoundary_natural _ _ _ _ (C.fractionOver_puncture p F)]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
