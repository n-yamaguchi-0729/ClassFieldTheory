/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleOpen
public import Nyll.SchemeTheory.Nisnevich.MilnorUnitGerms

/-! # The flag symbol on the overlap of the two principal opens -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {x : X} {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)

/-- Common domain of invertibility of the two parameters. -/
abbrev overlap : X.Opens := X.basicOpen c.t ⊓ X.basicOpen c.s

theorem overlap_le : c.overlap ≤ c.U := inf_le_left.trans (X.basicOpen_le c.t)

theorem t_le : X.basicOpen c.t ≤ c.U ⊓ awayPoint x := le_sup_left.trans c.cover.le

theorem s_le : X.basicOpen c.s ≤ c.U ⊓ awayPoint x := le_sup_right.trans c.cover.le

theorem not_mem_t_iff (q : Branch x) :
    q.val ∉ X.basicOpen c.t ↔ q.val = pointOfHeightOnePrime a.branch := by
  rw [X.mem_basicOpen c.t q.val (q.property.1.mem_open c.U.isOpen c.h),
    ← X.presheaf.germ_stalkSpecializes_apply c.h q.property.1, c.ht]
  exact not_isUnit_specializes_t_iff x a q

theorem mem_s : pointOfHeightOnePrime a.branch ∈ X.basicOpen c.s := by
  let h := pointOfHeightOnePrime_specializes a.branch
  rw [X.mem_basicOpen c.s _ (h.mem_open c.U.isOpen c.h),
    ← X.presheaf.germ_stalkSpecializes_apply c.h h, c.hs]
  exact isUnit_specializes_s x a

theorem generic_mem_overlap : genericPoint X ∈ c.overlap := by
  have h := genericPoint_specializes x
  constructor
  · apply (X.mem_basicOpen c.t _ (h.mem_open c.U.isOpen c.h)).mpr
    rw [← X.presheaf.germ_stalkSpecializes_apply c.h h, c.ht]
    exact (genericUnit x a.ht.ne_zero).isUnit
  · apply (X.mem_basicOpen c.s _ (h.mem_open c.U.isOpen c.h)).mpr
    rw [← X.presheaf.germ_stalkSpecializes_apply c.h h, c.hs]
    exact (genericUnit x (flag_s_ne_zero x a)).isUnit

theorem overlap_nonempty : Nonempty c.overlap := ⟨⟨_, c.generic_mem_overlap⟩⟩

/-- The invertible representatives on the intersection. -/
def b : Fin 2 → Γ(X, c.overlap)ˣ :=
  ![unitRes (show c.overlap ≤ X.basicOpen c.t from inf_le_left)
      (X.toRingedSpace.isUnit_res_basicOpen c.t).unit,
    unitRes (show c.overlap ≤ X.basicOpen c.s from inf_le_right)
      (X.toRingedSpace.isUnit_res_basicOpen c.s).unit]

theorem htb : (c.b 0 : Γ(X, c.overlap)) = X.presheaf.map (homOfLE c.overlap_le).op c.t := by
  have i : c.overlap ≤ X.basicOpen c.t := inf_le_left
  change X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE (X.basicOpen_le c.t)).op c.t) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem hsb : (c.b 1 : Γ(X, c.overlap)) = X.presheaf.map (homOfLE c.overlap_le).op c.s := by
  have i : c.overlap ≤ X.basicOpen c.s := inf_le_right
  change X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE (X.basicOpen_le c.s)).op c.s) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem symbol_eq :
    let : Nonempty c.overlap := c.overlap_nonempty
    RingMilnor.map (algebraMap Γ(X, c.overlap) X.functionField) 2 (symbol c.b) =
      flagSymbol x a := by
  intro hv
  exact flagSymbol_of_sections x a c.h c.overlap_le c.t c.s c.ht c.hs c.b c.htb c.hsb

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart
