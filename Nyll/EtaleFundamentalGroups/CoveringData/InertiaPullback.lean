/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaBound
import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceEmbedding

/-! # Pulling an inertia bound back along a dominant map of curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale
open TopologicalSpace EtaleFundamentalGroups.Inertia

namespace SplittingRule

attribute [local instance] isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {X Y C T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral C] [IsIntegral T]
    {D : SplittingRule X} {j : X ⟶ C} [IsOpenImmersion j] {B n : ℕ}

local notation "F" => X.functionField
local notation "L" => Y.functionField
local notation "Ω" => SeparableClosure F
local notation "Λ" => SeparableClosure L
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "pY" => Y.fromSpecStalk (genericPoint Y)
local notation "ηX" => (ξ F Ω ≫ pX)
local notation "ηY" => (ξ L Λ ≫ pY)

variable (i : Y ⟶ X) [IsDominant i] (l : Y ⟶ T) [IsOpenImmersion l]
    (f : T ⟶ C) [IsProper f] (hf : l ≫ f = i ≫ j)

/-- Choose a single pullback cover compatible with restriction of
automorphisms, including for inseparable morphisms of curves. -/
theorem Fits.exists_generic_pullback {N : OpenNormalSubgroup π₁ᵉᵗ(ηX)} (hN : D.Fits N) :
    letI : Algebra F L := (functionFieldMap i).toAlgebra
    ∃ e : Ω →+* Λ, (∀ a, e (algebraMap F Ω a) = algebraMap L Λ (algebraMap F L a)) ∧
      ∃ M : OpenNormalSubgroup π₁ᵉᵗ(ηY), (D.pull i).Fits M ∧
        M.toSubgroup.index ≤ N.toSubgroup.index ∧
        ∀ σ : Gal(Λ/L), ∃ τ : Gal(Ω/F), (∀ a, e (τ a) = σ (e a)) ∧
          ∀ m : ℕ, (fieldSourceAbsoluteGaloisHom L Λ pY σ ^ m ∈ M ↔
            fieldSourceAbsoluteGaloisHom F Ω pX τ ^ m ∈ N) := by
  let : Algebra F L := (functionFieldMap i).toAlgebra
  have hi : pY ≫ i = Spec.algebraMap F L ≫ pX := (functionFieldMap_fromSpecStalk i).symm
  obtain ⟨e, he, h⟩ := exists_compatible_embedding F L Ω Λ
  obtain ⟨s, hs⟩ := fieldSourceAbsoluteGaloisHom_embedding i pX pY hi e he
  refine ⟨e, he, coverSubgroup N i ηY s, hN.pull i ηY s, index_coverSubgroup_le N i ηY s, ?_⟩
  intro σ
  obtain ⟨τ, ht⟩ := h σ
  refine ⟨τ, ht, fun m => ?_⟩
  change s.conjAut (fundamentalGroupHom i ηY (fieldSourceAbsoluteGaloisHom L Λ pY σ ^ m))
    ∈ N ↔ _
  rw [map_pow, map_pow, hs σ τ ht]

include hf in
/-- The same exponent works after pullback. Inertia is tested at individual
prolongations, even when the quotient is nonabelian. -/
theorem InertiaBound.pull (h : D.InertiaBound j B n) : (D.pull i).InertiaBound l B n := by
  let : Algebra F L := (functionFieldMap i).toAlgebra
  have hi : pY ≫ i = Spec.algebraMap F L ≫ pX := (functionFieldMap_fromSpecStalk i).symm
  have hs : (pY ≫ l) ≫ f = Spec.algebraMap F L ≫ pX ≫ j := by
    rw [Category.assoc, hf, ← Category.assoc pY, hi, Category.assoc]
  obtain ⟨N, hN, hB, hn⟩ := h
  obtain ⟨e, he, M, hM, hB', ht⟩ := hN.exists_generic_pullback i
  refine ⟨M, hM, hB'.trans hB, ?_⟩
  intro y σ hσ
  have hcl : IsClosed ({f y.val} : Set C) := by
    simpa only [Set.image_singleton] using
      f.isClosedMap {y.val} (mem_closedPoints_iff.mp y.property)
  obtain ⟨τ, hτ, hm⟩ := ht σ
  exact (hm n).mpr (hn ⟨f y.val, mem_closedPoints_iff.mpr hcl⟩ τ
    (isInertiaAt_of_square (pX ≫ j) (pY ≫ l) f hs e he y.val σ τ hτ hσ))

end SplittingRule

end AlgebraicGeometry.FiniteEtale
