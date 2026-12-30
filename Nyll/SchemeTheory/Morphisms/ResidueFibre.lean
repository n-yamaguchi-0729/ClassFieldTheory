/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! # Rational and geometric lifts over finite residue fields -/

public section

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- A point of equal residue cardinality is rational over the base point. -/
theorem isIso_residue_of_card {y : Y} [Finite (Y.residueField y)]
    (h : Nat.card (X.residueField (f y)) = Nat.card (Y.residueField y)) :
    IsIso (f.residueFieldMap y) := by
  have := Finite.of_injective _ (f.residueFieldMap y).hom.injective
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨(f.residueFieldMap y).hom.injective, h⟩)

/-- A point whose residue extension is nontrivial contributes at most
the square of the reciprocal of the residue cardinality. -/
theorem card_residue_ge_sq {y : Y} [Finite (Y.residueField y)]
    (h : ¬ ∃ b : Spec (X.residueField (f y)) ⟶ Y,
      b ≫ f = X.fromSpecResidueField (f y)) :
    Nat.card (X.residueField (f y)) ^ 2 ≤ Nat.card (Y.residueField y) := by
  let E := X.residueField (f y)
  let F := Y.residueField y
  let : Algebra E F := (f.residueFieldMap y).hom.toAlgebra
  have : Finite E := Finite.of_injective _ (f.residueFieldMap y).hom.injective
  have : Module.Finite E F := Module.Finite.of_finite
  have he : Nat.card F = Nat.card E ^ Module.finrank E F := Module.natCard_eq_pow_finrank
  have hd : 2 ≤ Module.finrank E F := by
    by_contra! h'
    have hp := Module.finrank_pos (R := E) (M := F)
    rw [show Module.finrank E F = 1 by omega, pow_one] at he
    have := f.isIso_residue_of_card (y := y) he.symm
    apply h
    refine ⟨inv (Spec.map (f.residueFieldMap y)) ≫ Y.fromSpecResidueField y, ?_⟩
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField, IsIso.inv_hom_id_assoc]
  exact (Nat.pow_le_pow_right Nat.card_pos hd).trans_eq he.symm

/-- Over an algebraically closed field every point with finite residue
field admits a geometric lift above the specified embedding. -/
theorem exists_geometric_lift {x : X} (y : Y) [Finite (Y.residueField y)] (hy : f y = x)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra (X.residueField x) Ω] :
    ∃ b : Spec (.of Ω) ⟶ Y, b (closedPoint Ω) = y ∧
      b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫
        X.fromSpecResidueField x := by
  subst x
  let : Algebra (X.residueField (f y)) (Y.residueField y) := (f.residueFieldMap y).hom.toAlgebra
  have : Module.Finite (X.residueField (f y)) (Y.residueField y) := Module.Finite.of_finite
  let b : Y.residueField y →ₐ[X.residueField (f y)] Ω := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Y.fromSpecResidueField y,
    Y.fromSpecResidueField_apply y (Spec.map (CommRingCat.ofHom b.toRingHom) (closedPoint Ω)), ?_⟩
  have hb : f.residueFieldMap y ≫ CommRingCat.ofHom b.toRingHom =
      CommRingCat.ofHom (algebraMap (X.residueField (f y)) Ω) :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ b.commutes r)
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun k : X.residueField (f y) ⟶ CommRingCat.of Ω ↦
    Spec.map k ≫ X.fromSpecResidueField (f y)) hb

/-- Once the residue fields agree, a geometric lift at the specified
point is unique. -/
theorem eq_of_lifts {Ω : Type u} [Field Ω] (a b : Spec (.of Ω) ⟶ Y)
    (h : a (closedPoint Ω) = b (closedPoint Ω)) (he : a ≫ f = b ≫ f)
    [IsIso (f.residueFieldMap (a (closedPoint Ω)))] : a = b := by
  let y := a (closedPoint Ω)
  have ha := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Y a
  have hb := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Y b
  have hfac : ∃ k : Spec (.of Ω) ⟶ Spec (Y.residueField y),
      k ≫ Y.fromSpecResidueField y = b := by
    unfold y
    rw [h]
    exact ⟨_, hb⟩
  obtain ⟨l, hl⟩ := hfac
  let k := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo a))
  have hk : k ≫ Y.fromSpecResidueField y = a := ha
  have hi : Mono (Y.fromSpecResidueField y ≫ f) := by
    rw [← f.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have hkl : k = l := by
    rw [← cancel_mono (Y.fromSpecResidueField y ≫ f), ← Category.assoc, ← Category.assoc,
      hk, hl, he]
  exact hk.symm.trans (hkl.symm ▸ hl)

end AlgebraicGeometry.Scheme.Hom
