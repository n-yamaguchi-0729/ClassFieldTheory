/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferGeneration
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormTower

/-!
# Uniqueness of transfer on classes with split representatives

The projection formula determines a transfer on the span of symbols
whose entries split into linear factors in a chosen generator. This
also gives uniqueness on the whole Milnor ring of a simple extension
when all polynomials of smaller degree split.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow

variable (F : Type u) {E : Type u} [Field F] [Field E] [Algebra F E] (a : E) {n : ℕ}

local notation "ι" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

variable {F a} {B : Type v} [AddCommGroup B]

theorem linearSymbols_ext (f g : K E (n + 1) →+ B)
    (h : ∀ u : Eˣ, ∀ y : K F n, f (prepend u (map (ι) n y)) = g (prepend u (map (ι) n y)))
    {x : K E (n + 1)} (hx : x ∈ linearSymbols F a n) : f x = g x := by
  have he : linearSymbols F a n ≤ (f - g).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨u, -, y, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, h, sub_self]
  exact sub_eq_zero.mp (he hx)

theorem hom_ext_split (hs : splitUnits F a = ⊤) (f g : K E (n + 1) →+ B)
    (h : ∀ u : Eˣ, ∀ y : K F n, f (prepend u (map (ι) n y)) = g (prepend u (map (ι) n y))) :
    f = g := by
  apply AddMonoidHom.ext
  intro x
  apply linearSymbols_ext (a := a) f g h
  rw [linearSymbols_eq_top hs]
  trivial

omit [Algebra F E] in
theorem ring_ext (f g : MilnorKRing E →+ B)
    (h : ∀ n, ∀ x : K E n, f (toMilnorRing E n x) = g (toMilnorRing E n x)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  apply sub_eq_zero.mp
  refine mem_of_forall_milnorKSymbolProd_mem (H := (f - g).ker) ?_ x
  intro l
  have hl := milnorKSymbolProd_mem_milnorKGrading l
  rw [← range_toMilnorRing] at hl
  obtain ⟨y, hy⟩ := hl
  rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, ← hy, h, sub_self]

theorem transfer_eq_of_splitUnits (hs : splitUnits F a = ⊤)
    {f g : MilnorKRing E →+ MilnorKRing F}
    (hf : IsMilnorNorm F E f) (hg : IsMilnorNorm F E g) : f = g := by
  apply ring_ext
  intro m
  cases m with
  | zero =>
    intro x
    rw [toMilnorRing_zero_degree, map_zsmul, map_zsmul, hf.map_one, hg.map_one]
  | succ n =>
    have e : f.comp (toMilnorRing E (n + 1)) = g.comp (toMilnorRing E (n + 1)) := by
      apply hom_ext_split hs
      intro u y
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, toMilnorRing_prepend,
        toMilnorRing_map, hf.map_mul_right, hg.map_mul_right, hf.map_symbol, hg.map_symbol]
    exact DFunLike.congr_fun e

theorem transfer_eq_of_splits (b : PowerBasis F E)
    (hs : ∀ f : Polynomial F, f.natDegree < b.dim → f.Splits)
    {f g : MilnorKRing E →+ MilnorKRing F}
    (hf : IsMilnorNorm F E f) (hg : IsMilnorNorm F E g) : f = g :=
  transfer_eq_of_splitUnits (splitUnits_eq_top F b hs) hf hg

end AlgebraicGeometry.RingMilnor.BassTate
