/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FixedPoint
public import Nyll.SchemeTheory.Descent.StableAffine

/-! # Killing the value of a deck transformation with a smooth fixed point -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T} {j : Y ⟶ X} {s : Y ⟶ Y}
    {U : X.Opens} {t : T}

/-- An ordinary lift corresponds to the zeroth power. -/
theorem LiftValues.identity (h : LiftValues p φ U j s t) :
    LiftValues p φ U j (𝟙 Y) 0 := by
  intro F _ _ u hu n a ha he
  rw [smul_zero]
  rw [show End.of (𝟙 Y) = 1 from rfl, one_pow] at he
  exact (h u hu 0 a ha (by rwa [pow_zero])).trans (zero_smul _ _)

variable (p) [IsAffine X] [QuasiCompact p] [IsAffine Y] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)
    (j : Y ⟶ X) [LocallyOfFiniteType j]

include ht hφ in
/-- There can be no nonzero label on a periodic transformation fixing a
geometric point in the smooth locus. The cover may be ramified elsewhere. -/
theorem zero_of_smooth_fixed_point (U : X.Opens) (hu : Dense (j ⁻¹' (U : Set X)))
    (t : T) (he : LiftValues p φ U j s t) (n : ℕ) (hn : 0 < n) (hs : End.of s ^ n = 1)
    (hsj : s ≫ j = j) (x : Spec (.of Ω) ⟶ Y) (hsx : x ≫ s = x)
    (O : Y.Opens) (ho : Set.range x ⊆ O) [Smooth (O.ι ≫ j ≫ p)] : t = 0 := by
  obtain ⟨V, hv, hle, hx, b, hb⟩ := exists_stable_affine_nhd s x hsx hn hs O ho
  have : IsAffine V.toScheme := hv
  have : Smooth ((V.ι ≫ j) ≫ p) := by
    rw [Category.assoc, ← Scheme.homOfLE_ι Y hle, Category.assoc]
    infer_instance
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
  obtain ⟨E, _, _, y, hy⟩ := exists_finite_fixed_point b v hvb ((V.ι ≫ j) ≫ p)
    (by rw [← Category.assoc, hbj])
  have hvu : Dense ((V.ι ≫ j) ⁻¹' (U : Set X)) := hu.preimage V.ι.isOpenMap
  have h : LiftValues p φ U (V.ι ≫ j) b t := he.comp V.ι hb
  have h₁ := value_of_fixed_point p ht φ hφ (V.ι ≫ j) U hvu t h n hn hbn hbj y hy
  have h₀ := value_of_fixed_point p ht φ hφ (V.ι ≫ j) U hvu 0 h.identity
    1 Nat.one_pos (by rw [pow_one]; rfl) (Category.id_comp _) y (Category.comp_id _)
  exact h₁.symm.trans h₀

end HigherDimensionalClassFieldTheory.Wiesend
