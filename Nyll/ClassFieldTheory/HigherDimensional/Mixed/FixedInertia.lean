/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TwistSpecialization
public import Nyll.SchemeTheory.Descent.StableAffine
public import Nyll.SchemeTheory.Morphisms.ArithmeticFixedPoint

/-! # Vanishing of a mixed deck character at a regular fixed point -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y Z : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T} {U : X.Opens}
    {j : Y ⟶ X} {s : Y ⟶ Y} {t : T}

/-- An ordinary lift corresponds to the zeroth power. -/
theorem LiftValues.identity (h : LiftValues p φ U j s t) :
    LiftValues p φ U j (𝟙 Y) 0 := by
  intro F _ _ u hu n a ha he
  rw [smul_zero]
  rw [show End.of (𝟙 Y) = 1 from rfl, one_pow] at he
  exact (h u hu 0 a ha (by rwa [pow_zero])).trans (zero_smul _ _)

variable (p) [IsIntegral X] [IsAffine X] [IsDominant p] [IsIntegral Y] [IsAffine Y]
    [TopologicalSpace T] [DiscreteTopology T] (φ : Classes p →+ T) (hφ : Continuous φ)
    (j : Y ⟶ X) [LocallyOfFiniteType j] [IsDominant j]

include hφ in
/-- An inertia element has zero label if it fixes a geometric point
in the regular locus. Specialization is inside a stable affine open. -/
theorem zero_of_regular_fixed_point (U : X.Opens) (hu : genericPoint X ∈ U)
    (t : T) (he : LiftValues p φ U j s t) (n : ℕ) (hn : 0 < n) (hs : End.of s ^ n = 1)
    (ht : n • t = 0) (hsj : s ≫ j = j) {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ Y)
    (hsx : x ≫ s = x) (ho : Set.range x ⊆ regularLocus Y) : t = 0 := by
  let O : Y.Opens := ⟨regularLocus Y, (j ≫ p).arithmetic_regularLocus⟩
  obtain ⟨V, hv, hle, hx, b, hb⟩ := exists_stable_affine_nhd s x hsx hn hs O ho
  have : IsAffine V.toScheme := hv
  have : Nonempty V.toScheme := ⟨⟨_, hx (Set.mem_range_self (IsLocalRing.closedPoint Ω))⟩⟩
  have := Scheme.Hom.isDominant_of_isOpenImmersion V.ι
  have hV : IsRegular V.toScheme := by
    apply ((V.ι ≫ j ≫ p).arithmetic_regular_iff).mpr
    exact fun y ↦ (isRegularLocalRing_stalk_iff_of_isOpenImmersion V.ι y.val).mpr
      (hle y.val.property)
  have hbj : b ≫ V.ι ≫ j = V.ι ≫ j := by rw [← Category.assoc, hb, Category.assoc, hsj]
  have hbn : End.of b ^ n = 1 := by
    apply End.ext
    apply (cancel_mono V.ι).mp
    rw [intertwine_pow V.ι hb, hs]
    simp only [End.one_asHom, Category.comp_id, Category.id_comp]
  have hr : Set.range x ⊆ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  let v := IsOpenImmersion.lift V.ι x hr
  have hvx : v ≫ V.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hvb : v ≫ b = v := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hb, ← Category.assoc, hvx, hsx]
  obtain ⟨E, _, _, y, hy⟩ := exists_arithmetic_fixed_point b v hvb ((V.ι ≫ j) ≫ p)
    (by rw [← Category.assoc, hbj])
  have h : LiftValues p φ U (V.ι ≫ j) b t := he.comp V.ι hb
  have h₁ := value_of_fixed_point p φ hφ (V.ι ≫ j) hV U hu t h n hn hbn hbj ht y hy
  have h₀ := value_of_fixed_point p φ hφ (V.ι ≫ j) hV U hu 0 h.identity
    1 Nat.one_pos (by rw [pow_one]; rfl) (Category.id_comp _) (smul_zero _) y (Category.comp_id _)
  exact h₁.symm.trans h₀

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
