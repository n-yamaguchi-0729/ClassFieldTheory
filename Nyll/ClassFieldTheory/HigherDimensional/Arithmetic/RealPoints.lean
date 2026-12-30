/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.RealPoints
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.InfiniteNorm

/-! # Real splitting for the integral model of an extension of number fields -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry NumberField
open scoped ComplexConjugate

/-- The archimedean point of the ring of integers associated to an embedding. -/
def numberPoint (φ : K →+* ℂ) :
    Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of (𝓞 K)) :=
  complexPoint (φ.comp (algebraMap (𝓞 K) K))

theorem numberPoint_surjective : Function.Surjective (numberPoint K) := by
  intro p
  obtain ⟨φ, rfl⟩ := complexPoint_surjective (𝓞 K) p
  have hi : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := ℤ)
    ext n
    change φ (algebraMap ℤ (𝓞 K) n) = 0 ↔ n = 0
    simp only [algebraMap_int_eq, eq_intCast, map_intCast, Int.cast_eq_zero]
  refine ⟨IsFractionRing.lift hi, ?_⟩
  apply congrArg complexPoint
  exact RingHom.ext (IsFractionRing.lift_algebraMap hi)

theorem isRealPoint_numberPoint (φ : K →+* ℂ) :
    IsRealPoint (numberPoint K φ) ↔ ComplexEmbedding.IsReal φ := by
  rw [numberPoint, isRealPoint_complexPoint_iff, ComplexEmbedding.isReal_iff]
  exact ⟨fun h => IsFractionRing.ringHom_ext (A := 𝓞 K) h,
    fun h x => DFunLike.congr_fun h (algebraMap (𝓞 K) K x)⟩

variable (L : Type u) [Field L] [NumberField L] [Algebra K L]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))

omit [NumberField K] [NumberField L] in
theorem numberPoint_comp (φ : L →+* ℂ) :
    numberPoint L φ ≫ b = numberPoint K (φ.comp (algebraMap K L)) := by
  rw [numberPoint, complexPoint_comp]
  rfl

theorem splitsAtRealPoints_integerMap_iff :
    SplitsAtRealPoints b ↔ ∀ v : InfinitePlace K, v.IsUnramifiedIn L := by
  rw [isUnramifiedIn_iff_real_embeddings]
  constructor
  · intro h φ hp
    rw [← isRealPoint_numberPoint]
    apply h
    rwa [numberPoint_comp, isRealPoint_numberPoint]
  · intro h y hy
    obtain ⟨φ, rfl⟩ := numberPoint_surjective L y
    rw [numberPoint_comp, isRealPoint_numberPoint] at hy
    exact (isRealPoint_numberPoint L φ).mpr (h φ hy)

open CategoryTheory.Limits in
theorem splitsAtRealPoints_pullback_iff {T : Scheme.{u}}
    (j : T ⟶ Spec (.of (𝓞 K))) [IsIso j] :
    SplitsAtRealPoints (pullback.snd b j) ↔ ∀ v : InfinitePlace K, v.IsUnramifiedIn L := by
  rw [← splitsAtRealPoints_integerMap_iff]
  constructor
  · intro h y hy
    let w := y ≫ inv (pullback.fst b j)
    have hw : w ≫ pullback.fst b j = y := by
      simp only [w, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hw, isRealPoint_comp_iff]
    apply h
    rw [← isRealPoint_comp_iff _ j, Category.assoc, ← pullback.condition,
      ← Category.assoc, hw]
    exact hy
  · intro h y hy
    rw [← isRealPoint_comp_iff _ (pullback.fst b j)]
    apply h
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact hy.comp j

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
