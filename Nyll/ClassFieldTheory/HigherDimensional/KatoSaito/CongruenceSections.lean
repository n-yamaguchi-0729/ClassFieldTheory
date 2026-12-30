/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.UnitSections
public import Nyll.SchemeTheory.Nisnevich.SectionExactness
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Congruence units inside the sheaf of rational functions -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {Y : Scheme.{u}}

/-- Inclusion of the congruence sheaf into the objectwise sheaf of units. -/
def congruenceInclusion (I : X.IdealSheafData) : congruenceUnits I ⟶ unitSheaf X :=
  kernel.ι (reduce unitsCoefficients I) ≫ (unitSheafIso X).inv

theorem mono_congruenceInclusion (I : X.IdealSheafData) : Mono (congruenceInclusion I) := by
  unfold congruenceInclusion
  infer_instance

theorem relax_congruenceInclusion (h : I ≤ J) :
    relax unitsCoefficients h ≫ congruenceInclusion J = congruenceInclusion I := by
  unfold congruenceInclusion
  rw [← Category.assoc, relax_ι]

/-- A section lies in the image of the congruence sheaf precisely when
its restriction to the closed fibre is trivial. -/
theorem restrictUnits_eq_zero_iff (I : X.IdealSheafData) (V : X.Etale)
    (s : (unitSheaf X).obj.obj (op V)) :
    (restrictUnits I.subschemeι).hom.app (op V) s = 0 ↔
      ∃ y, (congruenceInclusion I).hom.app (op V) y = s := by
  have hinj := (AddCommGrpCat.mono_iff_injective
    ((closedUnitSheafIso I).hom.hom.app (op V))).mp inferInstance
  have h : (restrictUnits I.subschemeι).hom.app (op V) s = 0 ↔
      (reduce unitsCoefficients I).hom.app (op V) ((unitSheafIso X).hom.hom.app (op V) s) = 0 := by
    rw [← hinj.eq_iff, map_zero]
    change (restrictUnits I.subschemeι ≫ (closedUnitSheafIso I).hom).hom.app (op V) s = 0 ↔ _
    rw [restrictUnits_reduce]
    rfl
  rw [h, Sheaf.kernel_sections_eq_zero_iff]
  have hi := (AddCommGrpCat.mono_iff_injective
    ((unitSheafIso X).hom.hom.app (op V))).mp inferInstance
  apply exists_congr
  intro y
  rw [← hi.eq_iff (a := (congruenceInclusion I).hom.app (op V) y)]
  change _ ↔ (congruenceInclusion I ≫ (unitSheafIso X).hom).hom.app (op V) y = _
  rw [congruenceInclusion, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Monicity after restriction follows from schematic dominance, which
is preserved under the étale base changes in the small site. -/
theorem mono_restrictUnits (p : Y ⟶ X) [IsSchemeTheoreticallyDominant p] [QuasiCompact p] :
    Mono (restrictUnits p) := by
  have : ∀ V : X.Etaleᵒᵖ, Mono ((restrictUnits p).hom.app V) := by
    intro V
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b h
    have hu := congrArg (unitSections ((smallEtaleBaseChange p).obj V.unop)) h
    apply (unitSections V.unop).injective
    apply Additive.toMul.injective
    apply Units.ext
    have hp : Function.Injective (pullback.fst V.unop.hom p).appTop :=
      (pullback.fst V.unop.hom p).app_injective ⊤
    apply hp
    exact congrArg (fun x => x.toMul.val) hu
  have hm : Mono (restrictUnits p).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}).mono_of_mono_map hm

end HigherDimensionalClassFieldTheory.KatoSaito
