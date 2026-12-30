/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleMap

/-! # Norms on a horizontal curve in idèle and arithmetic coordinates -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale Topology

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "C" => Arithmetic.Classes K U

open IdeleGroup

/-- Supply an idèle class, including all its infinite components. -/
def fromNumberIdeleClass (a : IdeleClassGroup K) : Classes p :=
  (horizontalEquiv K j p).symm (Additive.ofMul (Arithmetic.fromIdeleClass K U a))

theorem surjective_fromNumberIdeleClass : Function.Surjective (fromNumberIdeleClass K j p) := by
  intro a
  obtain ⟨b, hb⟩ := Arithmetic.surjective_fromIdeleClass K U (horizontalEquiv K j p a).toMul
  exact ⟨b, (horizontalEquiv K j p).symm_apply_eq.mpr (congrArg Additive.ofMul hb)⟩

theorem fromNumberIdeleClass_eq_zero_iff (a : IdeleClassGroup K) :
    fromNumberIdeleClass K j p a = 0 ↔ a ∈ Arithmetic.interiorUnitClasses K U := by
  rw [← Arithmetic.fromIdeleClass_ker, MonoidHom.mem_ker, fromNumberIdeleClass,
    map_eq_zero_iff _ (horizontalEquiv K j p).symm.injective]
  rfl

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : Y ⟶ X) (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

theorem horizontalEquiv_transfer [LocallyOfFiniteType f]
    (g : Classes q →+ Classes p) (hg : Continuous g)
    (he : let := p.arithmetic_jacobson
      ∀ a, g (cycles q a) = cycles p (ZeroCycle.push f a)) (a : Classes q) :
    (horizontalEquiv K j p (g a)).toMul =
      Arithmetic.push K L j i f hf (horizontalEquiv L i q a).toMul := by
  let m := Arithmetic.push K L j i f hf
  have := p.arithmetic_jacobson
  have : T2Space (Additive C) := inferInstanceAs (T2Space (CurveModel.horizontal K j).Group)
  have h : (fun b ↦ horizontalEquiv K j p (g b)) =
      (fun b ↦ Additive.ofMul (m (horizontalEquiv L i q b).toMul)) := by
    apply (cycles_dense q).equalizer ((horizontalEquiv K j p).continuous.comp hg)
      (m.continuous.comp (horizontalEquiv L i q).continuous)
    funext b
    change horizontalEquiv K j p (g (cycles q b)) =
      Additive.ofMul (m (horizontalEquiv L i q (cycles q b)).toMul)
    rw [he, horizontalEquiv_cycles, horizontalEquiv_cycles]
    exact congrArg Additive.ofMul (Arithmetic.push_cycles K L j i f hf b).symm
  exact congrArg Additive.toMul (congr_fun h a)

theorem horizontalEquiv_mapClasses [LocallyOfFiniteType f] (a : Classes q) :
    (horizontalEquiv K j p (mapClasses q p f a)).toMul =
      Arithmetic.push K L j i f hf (horizontalEquiv L i q a).toMul :=
  horizontalEquiv_transfer K j p L i q f hf _ (continuous_mapClasses q p f)
    (mapClasses_cycles q p f) a

theorem horizontalEquiv_push [IsFinite f] (a : Classes q) :
    (horizontalEquiv K j p (push q p f a)).toMul =
      Arithmetic.push K L j i f hf (horizontalEquiv L i q a).toMul :=
  horizontalEquiv_transfer K j p L i q f hf _ (continuous_push q p f) (push_cycles q p f) a

include hf in
/-- The norm agrees with the full classical norm, without any Galois hypothesis. -/
theorem push_fromNumberIdeleClass [IsFinite f] (a : IdeleClassGroup L) :
    push q p f (fromNumberIdeleClass L i q a) =
      fromNumberIdeleClass K j p (ideleClassNorm K L a) := by
  apply (horizontalEquiv K j p).injective
  apply Additive.toMul.injective
  rw [horizontalEquiv_push K j p L i q f hf, fromNumberIdeleClass, fromNumberIdeleClass,
    ContinuousAddEquiv.apply_symm_apply, ContinuousAddEquiv.apply_symm_apply]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
