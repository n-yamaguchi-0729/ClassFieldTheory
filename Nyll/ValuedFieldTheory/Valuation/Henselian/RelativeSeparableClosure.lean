/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Henselian
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete

/-! # Henselianity of the relative separable closure

A simple root of a polynomial over a valued subfield is separable over
that subfield. In a Henselian extension this makes every relatively
separably closed subfield Henselian, for valuations of any rank.
In particular this applies to the relative separable closure inside
a complete discretely valued field. -/

public section

namespace ValuationTheory.Henselian

open IsLocalRing Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem isSeparable_of_simple_root (f : K[X]) (hf : f.Monic) (x : L)
    (hx : aeval x f = 0) (hd : aeval x (derivative f) ≠ 0) : IsSeparable K x := by
  have hi : IsIntegral K x := ⟨f, hf, hx⟩
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
  intro he
  obtain ⟨g, hg⟩ := minpoly.dvd K x hx
  apply hd
  rw [hg, derivative_mul, he, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

private theorem isUnit_eval_of_congruent {R : Type*} [CommRing R] [IsLocalRing R]
    (p : R[X]) {x y : R} (hxy : x - y ∈ maximalIdeal R)
    (hy : IsUnit (p.eval y)) : IsUnit (p.eval x) := by
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hxy
  rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, hxy, eval_map_apply]
  exact (residue_ne_zero_iff_isUnit _).mpr hy

/-- A relatively separably closed subfield of a Henselian valued field
is Henselian for the restricted valuation. -/
theorem henselianLocalRing_comap_of_separableClosure_eq_bot
    (V : ValuationSubring L) [HenselianRing V (maximalIdeal V)]
    (h : separableClosure K L = ⊥) :
    HenselianLocalRing ↥(V.comap (algebraMap K L)) := by
  let R := V.comap (algebraMap K L)
  let i := V.comapHom (algebraMap K L)
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a ha hd
  have hfa : (f.map i).eval (i a) ∈ maximalIdeal V := by
    rw [eval_map_apply]
    exact map_nonunit i _ ha
  have hda : IsUnit ((derivative (f.map i)).eval (i a)) := by
    rw [derivative_map, eval_map_apply]
    exact hd.map i
  obtain ⟨x, hx, hxa⟩ := HenselianRing.is_henselian (I := maximalIdeal V)
    (f.map i) (hf.map i) (i a) hfa (hda.map (Ideal.Quotient.mk _))
  have hu := isUnit_eval_of_congruent _ hxa hda
  have hev (g : R[X]) :
      aeval (x : L) (g.map (algebraMap R K)) = algebraMap V L ((g.map i).eval x) := by
    rw [aeval_def, eval₂_map, ← eval_map_apply, eval_map, eval₂_map,
      V.algebraMap_comp_comapHom]
    rfl
  have hs : IsSeparable K (x : L) := by
    apply isSeparable_of_simple_root _ (hf.map (algebraMap R K))
    · rw [hev, hx, map_zero]
    · rw [derivative_map, hev, ← derivative_map]
      exact (hu.map (algebraMap V L)).ne_zero
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp (h ▸ mem_separableClosure_iff.mpr hs)
  let b : R := ⟨y, show algebraMap K L y ∈ V from hy.symm ▸ x.property⟩
  have hb : i b = x := Subtype.ext hy
  refine ⟨b, ?_, ?_⟩
  · have hi : Function.Injective i := fun _ _ he =>
      Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val he))
    apply hi
    rw [map_zero, ← eval_map_apply, hb]
    exact hx
  · rw [← maximalIdeal_comap i, Ideal.mem_comap, map_sub, hb]
    exact hxa

variable (K) in
/-- The relative separable closure in a Henselian extension is Henselian. -/
theorem henselianLocalRing_separableClosure
    (V : ValuationSubring L) [HenselianRing V (maximalIdeal V)] :
    HenselianLocalRing ↥(V.comap (algebraMap (separableClosure K L) L)) := by
  apply henselianLocalRing_comap_of_separableClosure_eq_bot
  apply bot_unique
  intro x hx
  have hs := IsSeparable.of_algebra_isSeparable_of_isSeparable K
    (mem_separableClosure_iff.mp hx)
  exact IntermediateField.mem_bot.mpr ⟨⟨x, mem_separableClosure_iff.mpr hs⟩, rfl⟩

variable (K L) in
/-- The valuation ring on the separable part of a complete discretely
valued extension is Henselian. -/
theorem henselianLocalRing_separableClosure_of_complete
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    [(Valued.v : Valuation L Γ).IsRankOneDiscrete] [CompleteSpace L] :
    HenselianLocalRing ↥((Valued.v : Valuation L Γ).valuationSubring.comap
      (algebraMap (separableClosure K L) L)) := by
  let := Valuations.rankOneDiscreteValuationSubring_isAdicComplete (K := L)
  exact henselianLocalRing_separableClosure K _

end ValuationTheory.Henselian
