/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenEtaleSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleChart
public import Nyll.SchemeTheory.Nisnevich.MilnorStalk

/-! # Weighted symbols on two-open flag charts

Choose a representative of the local Milnor coefficient on the same
neighbourhood as the parameters. On their common domain of invertibility
prepend both parameters and compare with the resulting rational symbol.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ}

theorem exists_weightedFlagChart [NoetherianSpace X] (x : X)
    (a : ParameterFlag (X.presheaf.stalk x)) (z : K (X.presheaf.stalk x) n) :
    ∃ (c : FlagChart x a) (w : K Γ(X, c.U) n),
      RingMilnor.map (X.presheaf.germ c.U x c.h).hom n w = z := by
  obtain ⟨c⟩ := nonempty_flagChart x a
  obtain ⟨V, hx, w, rfl⟩ := exists_milnorGerm x z
  have h : x ∈ V ⊓ c.U := ⟨hx, c.h⟩
  have i : V ⊓ c.U ≤ c.U := inf_le_right
  obtain ⟨d, j, _⟩ := exists_flagChart_of_sections x a h
    (X.presheaf.map (homOfLE i).op c.t) (X.presheaf.map (homOfLE i).op c.s)
    ((X.presheaf.germ_res_apply (homOfLE i) x h c.t).trans c.ht)
    ((X.presheaf.germ_res_apply (homOfLE i) x h c.s).trans c.hs)
  exact ⟨d, _, milnorGerm_res d.h (j.trans inf_le_left) w⟩

namespace FlagChart

variable {x : X} {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)

/-- The flag symbol with the coefficient restricted to the common domain. -/
def weightedSymbol (z : K Γ(X, c.U) n) : K Γ(X, c.overlap) (n + 2) :=
  prepend (c.b 0) (prepend (c.b 1)
    (RingMilnor.map (X.presheaf.map (homOfLE c.overlap_le).op).hom n z))

theorem weightedSymbol_eq (z : K Γ(X, c.U) n) :
    let : Nonempty c.overlap := c.overlap_nonempty
    RingMilnor.map (algebraMap Γ(X, c.overlap) X.functionField) (n + 2) (c.weightedSymbol z) =
      Weighted.flagSymbol x a (RingMilnor.map (X.presheaf.germ c.U x c.h).hom n z) := by
  intro hv
  let g := algebraMap Γ(X, c.overlap) X.functionField
  let i := (X.presheaf.map (homOfLE c.overlap_le).op).hom
  have he : g.comp i = (algebraMap (X.presheaf.stalk x) X.functionField).comp
      (X.presheaf.germ c.U x c.h).hom := by
    let : Nonempty c.U := ⟨⟨x, c.h⟩⟩
    apply RingHom.ext
    intro r
    change X.germToFunctionField c.overlap
      (X.presheaf.map (homOfLE c.overlap_le).op r) =
        algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ c.U x c.h r)
    rw [X.algebraMap_germ_eq_germToFunctionField c.h r]
    exact X.presheaf.germ_res_apply (homOfLE c.overlap_le) (genericPoint X)
      c.generic_mem_overlap r
  rw [weightedSymbol, Weighted.flagSymbol, map_prepend, map_prepend,
    genericUnit_of_section x c.h c.overlap_le a.ht.ne_zero c.t c.ht _ c.htb,
    genericUnit_of_section x c.h c.overlap_le (flag_s_ne_zero x a) c.s c.hs _ c.hsb,
    ← AddMonoidHom.comp_apply (RingMilnor.map g n), ← RingMilnor.map_comp, he,
    RingMilnor.map_comp, AddMonoidHom.comp_apply]

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} [Etale f] {y : Y}
    {a : ParameterFlag (X.presheaf.stalk (f y))} (c : FlagChart (f y) a)
    (e : PointExcision f (f y) y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 2)

theorem pull_weightedSymbol (z : K Γ(X, c.U) n) :
    RingMilnor.map (f.appLE c.overlap (c.pull e hd).overlap (c.preimage_overlap e hd).ge).hom
      (n + 2) (c.weightedSymbol z) =
        (c.pull e hd).weightedSymbol (RingMilnor.map (f.app c.U).hom n z) := by
  let i := (c.preimage_overlap e hd).ge
  let g := (f.appLE c.overlap (c.pull e hd).overlap i).hom
  have h := f.map_appLE i (homOfLE c.overlap_le).op
  have he : g.comp (X.presheaf.map (homOfLE c.overlap_le).op).hom =
      (Y.presheaf.map (homOfLE (c.pull e hd).overlap_le).op).hom.comp (f.app c.U).hom :=
    RingHom.ext fun r => ConcreteCategory.congr_hom h r
  have hb (k : Fin 2) : Units.map g.toMonoidHom (c.b k) = (c.pull e hd).b k :=
    congrFun (c.pull_b e hd) k
  simp only [weightedSymbol]
  rw [map_prepend, map_prepend, hb, hb,
    ← AddMonoidHom.comp_apply (RingMilnor.map g n), ← RingMilnor.map_comp, he]
  erw [RingMilnor.map_comp (f.app c.U).hom
      (Y.presheaf.map (homOfLE (c.pull e hd).overlap_le).op).hom n,
    AddMonoidHom.comp_apply]

end FlagChart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
