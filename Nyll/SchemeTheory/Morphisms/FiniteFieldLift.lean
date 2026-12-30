/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift

/-! # Lifting field-valued points across changes of finite base fields -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "ι" F:max E:max => Spec.map (CommRingCat.ofHom (algebraMap F E))

/-- A point defined over a finite field `F` admits a lift after an extension
of `F` of degree exactly `[K : k]`. The extension need not be minimal. -/
theorem exists_liftSpec_finiteField (F : Type u) [Field F] [Finite F] [Algebra k F] :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
        (v : Spec (.of E) ⟶ Spec (.of K)),
      (ι F E) ≫ ι k F = v ≫ ι k K ∧ Module.finrank F E = Module.finrank k K := by
  have : Module.Finite k K := .of_finite
  let n := Module.finrank k K
  have : NeZero n := ⟨Module.finrank_pos.ne'⟩
  have : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) n)
  let : Algebra k E := Algebra.compHom E (algebraMap k F)
  have : IsScalarTower k F E := .of_algebraMap_eq fun _ ↦ rfl
  have hn : Module.finrank F E = n :=
    ULift.algEquiv.toLinearEquiv.finrank_eq.trans (FiniteField.finrank_extension F _ _)
  obtain ⟨j⟩ : Nonempty (K →ₐ[k] E) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := K) (L := E) (by
      rw [← Module.finrank_mul_finrank k F E, hn]
      exact dvd_mul_left _ _)
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom j.toRingHom), ?_, hn⟩
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact congrArg ULift.down (j.commutes a).symm

/-- A closed subscheme containing the fibre over a point also contains the
point after an extension of its field of definition by the degree of the
base extension. -/
theorem exists_liftSpec_of_range_subset {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (j : Y ⟶ Limits.pullback p (ι k K)) [IsClosedImmersion j]
    {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X)
    (h : (Limits.pullback.fst p (ι k K)) ⁻¹' Set.range x ⊆ Set.range j) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E) (y : Spec (.of E) ⟶ Y),
      y ≫ j ≫ Limits.pullback.fst p (ι k K) = ι F E ≫ x ∧
        Module.finrank F E = Module.finrank k K := by
  let : Algebra k F := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have hx : ι k F = x ≫ p := Spec.map_preimage _
  obtain ⟨E, _, _, _, v, he, hn⟩ := exists_liftSpec_finiteField (k := k) K F
  let t : Spec (.of E) ⟶ Limits.pullback p (ι k K) :=
    Limits.pullback.lift ((ι F E) ≫ x) v (by rw [Category.assoc, ← hx, he])
  let f := Limits.pullback.fst p (ι k K)
  have ht : t ≫ f = (ι F E) ≫ x := Limits.pullback.lift_fst _ _ _
  have hs : Set.range t ⊆ Set.range j := by
    rintro _ ⟨w, rfl⟩
    apply h
    change f (t w) ∈ Set.range x
    rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  obtain ⟨y, hy⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset j t hs
  exact ⟨E, inferInstance, inferInstance, inferInstance, y,
    (Category.assoc y j f).symm.trans ((congrArg (· ≫ f) hy).trans ht), hn⟩

variable {X C U : Scheme.{u}}

/-- All finite-field-valued points supported in `S` lift after extensions
of one fixed degree `n` of their respective fields of definition. -/
def Scheme.Hom.LiftsFiniteFieldPoints (i : C ⟶ X) (S : Set X) (n : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), Set.range x ⊆ S →
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E) (y : Spec (.of E) ⟶ C),
      y ≫ i = ι F E ≫ x ∧ Module.finrank F E = n

/-- Lifting with a fixed degree is preserved by arbitrary base change. -/
theorem Scheme.Hom.LiftsFiniteFieldPoints.pullback_snd {i : C ⟶ X} {S : Set X} {n : ℕ}
    (h : i.LiftsFiniteFieldPoints S n) (j : U ⟶ X) :
    (pullback.snd i j).LiftsFiniteFieldPoints (j ⁻¹' S) n := by
  intro F _ _ x hx
  have hx' : Set.range (x ≫ j) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact hx (Set.mem_range_self z)
  obtain ⟨E, fld, fin, alg, y, hy, hn⟩ := h (x ≫ j) hx'
  let z : Spec (.of E) ⟶ pullback i j :=
    pullback.lift y (ι F E ≫ x) (by rw [Category.assoc, hy])
  exact ⟨E, fld, fin, alg, z, pullback.lift_snd _ _ _, hn⟩

/-- Intersecting with an open of the target gives an open of the source,
still finite over the target open and with the same lifting degree. -/
theorem Scheme.Hom.LiftsFiniteFieldPoints.restrict {i : C ⟶ X} [IsFinite i]
    {S : Set X} {n : ℕ} (h : i.LiftsFiniteFieldPoints S n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    IsOpenImmersion (pullback.fst i j) ∧ IsFinite (pullback.snd i j) ∧
      (pullback.snd i j).LiftsFiniteFieldPoints (j ⁻¹' S) n :=
  ⟨inferInstance, inferInstance, h.pullback_snd j⟩

end AlgebraicGeometry
