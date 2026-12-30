/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PointedGaloisFiber
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Residue degrees as multiplicities of deck translates -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (W : FiniteEtale X)

/-- Among the lifts of a geometric point, the multiplicity of an actual
point with finite residue field is its residue degree. -/
theorem natCard_lifts_at_point (y : W.left) [Finite (W.left.residueField y)] :
    let K := X.residueField (W.hom y)
    let Ω := AlgebraicClosure K
    let x := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ X.fromSpecResidueField (W.hom y)
    Nat.card {t : Over.mk x ⟶ W.toComma // t.left (IsLocalRing.closedPoint Ω) = y} =
      W.hom.residueDegree y := by
  intro K Ω x
  let L := W.left.residueField y
  let _ : Algebra K L := (W.hom.residueFieldMap y).hom.toAlgebra
  have : Finite K := Finite.of_injective (algebraMap K L) (algebraMap K L).injective
  have : Module.Finite K L := .of_finite
  let P := {t : Over.mk x ⟶ W.toComma // t.left (IsLocalRing.closedPoint Ω) = y}
  have hc (i : L ⟶ CommRingCat.of Ω) :
      (Spec.map i ≫ W.left.fromSpecResidueField y) ≫ W.hom = x ↔
        W.hom.residueFieldMap y ≫ i = CommRingCat.ofHom (algebraMap K Ω) := by
    dsimp only [x]
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (W.hom.residueFieldMap y ≫ i) ≫ X.fromSpecResidueField (W.hom y) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ X.fromSpecResidueField (W.hom y) ↔ _
    rw [cancel_mono, Spec.map_inj]
  let e : (L →ₐ[K] Ω) → P := fun φ ↦
    ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ W.left.fromSpecResidueField y)
      ((hc _).mpr (by ext a; exact φ.commutes a)), W.left.fromSpecResidueField_apply y _⟩
  have he : Function.Bijective e := by
    constructor
    · intro φ ψ h
      have h' := congrArg (fun t : P ↦ t.val.left) h
      change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ W.left.fromSpecResidueField y =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ W.left.fromSpecResidueField y at h'
      have hij := Spec.map_injective ((cancel_mono (W.left.fromSpecResidueField y)).mp h')
      exact AlgHom.ext fun a ↦ congrArg (fun i : L ⟶ CommRingCat.of Ω ↦ i.hom a) hij
    · rintro ⟨t, ht⟩
      obtain ⟨⟨z, i⟩, hi⟩ := (W.left.SpecToEquivOfField Ω).symm.surjective t.left
      change Spec.map i ≫ W.left.fromSpecResidueField z = t.left at hi
      erw [← hi, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at ht
      subst z
      have h := (hc i).mp (by rw [hi]; exact t.w)
      let φ : L →ₐ[K] Ω :=
        { i.hom with
          commutes' := fun a ↦ congrArg (fun g : K ⟶ CommRingCat.of Ω ↦ g.hom a) h }
      exact ⟨φ, Subtype.ext (Over.OverMorphism.ext hi)⟩
  exact (Nat.card_congr (Equiv.ofBijective e he)).symm.trans
    (AlgHom.natCard_of_splits K L Ω (fun _ ↦ IsAlgClosed.splits _))

/-- The number of deck transformations carrying one point to another in
the same fibre equals the residue degree of the target. -/
theorem natCard_deck_at_point [ConnectedSpace X] [IsGalois W] (z y : W.left)
    [Finite (W.left.residueField y)] (h : W.hom z = W.hom y) :
    Nat.card {σ : Aut W // σ.asIso.hom.left z = y} = W.hom.residueDegree y := by
  let K := X.residueField (W.hom y)
  let Ω := AlgebraicClosure K
  let x := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ X.fromSpecResidueField (W.hom y)
  obtain ⟨s, hs, hz⟩ := exists_geometricPoint_lift_through W x z
    (h.trans (X.fromSpecResidueField_apply (W.hom y) _).symm)
  let p : Over.mk x ⟶ W.toComma := Over.homMk s hs
  let a := (fiberObjEquivHom x W).symm p
  let e := (evaluationEquivOfIsGalois (fiber x) W a).trans (fiberObjEquivHom x W)
  have he (σ : Aut W) : (e σ).left = s ≫ σ.asIso.hom.left := by
    dsimp only [e, Equiv.trans_apply]
    rw [evaluationEquivOfIsGalois_apply, ← fiberObjEquivHom_naturality]
    dsimp only [a]
    rw [Equiv.apply_symm_apply]
    rfl
  refine (Nat.card_congr (Equiv.subtypeEquiv e ?_)).trans (natCard_lifts_at_point W y)
  intro σ
  rw [he]
  change σ.asIso.hom.left z = y ↔ σ.asIso.hom.left (s (IsLocalRing.closedPoint Ω)) = y
  rw [hz]

end AlgebraicGeometry.FiniteEtale
