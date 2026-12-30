/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.TwistedLift
public import Nyll.SchemeTheory.Descent.AffineTwist
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Etale.Field
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

/-! # Smoothness and finite fibres on Frobenius twists -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SemilinearDescent

variable (E L : Type u) [Field E] [Finite E] [Field L] [Finite L] [Algebra E L]

theorem etale_constants : Etale (Spec.algebraMap E L) := by
  have : Module.Finite E L := Module.Finite.of_finite
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have : Algebra.Etale E L :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr this)

omit [Finite E] in
theorem finite_constants : IsFinite (Spec.algebraMap E L) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr Module.Finite.of_finite)

section

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K]
    {X Y : Scheme.{u}} {p : Y ⟶ Spec (.of k)} {j : Y ⟶ X} {s : Y ⟶ Y}
    {x : Spec (.of k) ⟶ Y} (D : Twist K p j s x)

theorem Twist.etale_a : Etale D.a :=
  MorphismProperty.of_isPullback (P := @Etale) D.src (etale_constants k K)

theorem Twist.etale_b : Etale D.b :=
  MorphismProperty.of_isPullback (P := @Etale) D.tgt (etale_constants k K)

theorem Twist.finite_a : IsFinite D.a :=
  MorphismProperty.of_isPullback (P := @IsFinite) D.src (finite_constants k K)

theorem Twist.surjective_b : Surjective D.b := by
  have h : Surjective (Spec.algebraMap k K) := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback (P := @Surjective) D.tgt h

theorem Twist.smooth [Smooth p] : Smooth D.q := by
  have := D.etale_a
  have := D.etale_b
  have := D.surjective_b
  have : Smooth (D.b ≫ D.q) := by rw [← D.tgt.w, D.src.w]; infer_instance
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth D.b D.q

/-- Quasi-finiteness is needed only on affine opens of the twist. -/
theorem Twist.finite_fibres [LocallyQuasiFinite j] [QuasiCompact j] (u : X) :
    (D.i ⁻¹' {u}).Finite := by
  have := D.finite_a
  have h := (D.a ≫ j).finite_preimage_singleton u
  rw [D.over] at h
  refine (h.image D.b).subset ?_
  intro v hv
  obtain ⟨w, rfl⟩ := D.surjective_b.surj v
  exact ⟨w, hv, rfl⟩

/-- The inverse image of a dense open of the original base still meets
any nonempty open of the twist if its preimage was dense upstairs. -/
theorem Twist.dense_preimage (U : Set X) (h : Dense (j ⁻¹' U)) :
    Dense (D.i ⁻¹' U) := by
  have := D.etale_a
  have hd : Dense ((D.a ≫ j) ⁻¹' U) := h.preimage D.a.isOpenMap
  rw [D.over] at hd
  exact (D.surjective_b.surj.denseRange.dense_image D.b.continuous hd).mono
    (Set.image_preimage_subset D.b (D.i ⁻¹' U))

end

end AlgebraicGeometry.SemilinearDescent
