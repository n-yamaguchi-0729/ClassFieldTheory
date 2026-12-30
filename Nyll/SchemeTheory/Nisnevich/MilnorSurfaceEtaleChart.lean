/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleOverlap
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Pullback of the two-open flag chart

Point excision preserves the puncture. Thus both principal opens,
their intersection, and the invertible representatives on the
intersection pull back to the corresponding data on the new chart. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart

open RingMilnor RingMilnor.Surface

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y] {f : Y ⟶ X} [Etale f] {y : Y}
    {a : ParameterFlag (X.presheaf.stalk (f y))} (c : FlagChart (f y) a)
    (e : PointExcision f (f y) y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 2)

/-- Pull back the chart along a pointed étale excision. -/
def pull : FlagChart y (pullFlag f y hd a) where
  U := f ⁻¹ᵁ c.U
  h := c.h
  t := f.app c.U c.t
  s := f.app c.U c.s
  ht := by rw [← f.germ_stalkMap_apply c.U y c.h, c.ht, pullFlag_t]
  hs := by rw [← f.germ_stalkMap_apply c.U y c.h, c.hs, pullFlag_s]
  cover := by
    rw [← Scheme.preimage_basicOpen, ← Scheme.preimage_basicOpen, ← Hom.preimage_sup, c.cover,
      Hom.preimage_inf, e.preimage]

theorem pull_U : (c.pull e hd).U = f ⁻¹ᵁ c.U := rfl

theorem pull_t : (c.pull e hd).t = f.app c.U c.t := rfl

theorem pull_s : (c.pull e hd).s = f.app c.U c.s := rfl

theorem preimage_t : f ⁻¹ᵁ X.basicOpen c.t = Y.basicOpen (c.pull e hd).t :=
  Scheme.preimage_basicOpen f c.t

theorem preimage_s : f ⁻¹ᵁ X.basicOpen c.s = Y.basicOpen (c.pull e hd).s :=
  Scheme.preimage_basicOpen f c.s

theorem preimage_overlap : f ⁻¹ᵁ c.overlap = (c.pull e hd).overlap :=
  congrArg₂ (· ⊓ ·) (c.preimage_t e hd) (c.preimage_s e hd)

theorem pull_b :
    Units.map (f.appLE c.overlap (c.pull e hd).overlap (c.preimage_overlap e hd).ge).hom.toMonoidHom
      ∘ c.b = (c.pull e hd).b := by
  let i := (c.preimage_overlap e hd).ge
  have h : X.presheaf.map (homOfLE c.overlap_le).op ≫
      f.appLE c.overlap (c.pull e hd).overlap i =
        f.app c.U ≫ Y.presheaf.map (homOfLE (c.pull e hd).overlap_le).op :=
    f.map_appLE i (homOfLE c.overlap_le).op
  funext k
  apply Units.ext
  change f.appLE c.overlap (c.pull e hd).overlap i (c.b k : Γ(X, c.overlap)) =
    ((c.pull e hd).b k : Γ(Y, (c.pull e hd).overlap))
  fin_cases k
  · erw [c.htb, (c.pull e hd).htb]
    exact ConcreteCategory.congr_hom h c.t
  · erw [c.hsb, (c.pull e hd).hsb]
    exact ConcreteCategory.congr_hom h c.s

theorem pull_symbol :
    RingMilnor.map (f.appLE c.overlap (c.pull e hd).overlap (c.preimage_overlap e hd).ge).hom 2
        (symbol c.b) = symbol (c.pull e hd).b := by
  rw [map_symbol, pull_b]

include c e in
theorem image_branch :
    f (pointOfHeightOnePrime (pullFlag f y hd a).branch) = pointOfHeightOnePrime a.branch := by
  let b := pullFlag f y hd a
  let z : Branch y := heightOnePrimeEquivCoheightOneGenerization y b.branch
  let w : Branch (f y) := ⟨f z.val, z.property.1.map f.continuous,
    (coheight_eq_of_etale f z.val).trans z.property.2⟩
  apply (c.not_mem_t_iff w).mp
  change z.val ∉ f ⁻¹ᵁ X.basicOpen c.t
  rw [c.preimage_t e hd]
  exact ((c.pull e hd).not_mem_t_iff z).mpr rfl

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart
