/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource

/-! # Transport a generic Frobenius equation to a residue lift -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X]
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {p : Spec (.of F) ⟶ X} {σ : Gal(Ω/F)}
    {k : Type u} [Field k] [Finite k] {x : Spec (.of k) ⟶ X}

local notation "z" => (ξ F Ω ≫ p)

/-- If the generic Galois action is a given endomorphism at one lift,
an arithmetic Frobenius representative forces the same equation on a
geometric lift above the given finite-field point. -/
theorem IsFieldFrobenius.exists_residue_lift
    (h : IsFieldFrobenius z x (fieldSourceAbsoluteGaloisHom F Ω p σ))
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsFiniteEtale f] (d : Y ⟶ Y) (hd : d ≫ f = f)
    (v : Spec (.of Ω) ⟶ Y) (hv : v ≫ f = z)
    (hs : v ≫ d = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v) :
    let := Fintype.ofFinite k
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (_ : IsSepClosure k κ) (_ : IsSepClosed κ)
      (y : Spec (.of κ) ⟶ Y), y ≫ f = ξ k κ ≫ x ∧
        y ≫ d = Spec.map (CommRingCat.ofHom
          (FiniteField.frobeniusAlgEquivOfAlgebraic k κ).toRingHom) ≫ y := by
  intro fin
  obtain ⟨κ, hκ, aκ, hsep, hclosed, t, ht⟩ := h
  let W : FiniteEtale X := FiniteEtale.mk f
  let δ : W ⟶ W := MorphismProperty.Over.homMk d hd
  let v' : Over.mk z ⟶ W.toComma := Over.homMk v hv
  let w := (fiberObjEquivHom z W).symm v'
  let g := fieldSourceAbsoluteGaloisHom F Ω p σ
  have hw : g.asIso.hom.app W w = (fiber z).map δ w := by
    apply (fiberObjEquivHom z W).injective
    apply Over.OverMorphism.ext
    rw [← fiberObjEquivHom_naturality, show fiberObjEquivHom z W w = v' from
      Equiv.apply_symm_apply _ v']
    dsimp only [g]
    rw [fieldSourceAbsoluteGaloisHom_apply_toAut, fundamentalGroupHom_field_fiberLift,
      show fiberObjEquivHom z W w = v' from Equiv.apply_symm_apply _ v']
    exact hs.symm
  let b := ξ k κ ≫ x
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let r := fieldSourceAbsoluteGaloisHom k κ x τ
  have ht' : t.conjAut r = g := ht
  have hc : g.asIso.hom.app W ≫ t.inv.app W = t.inv.app W ≫ r.asIso.hom.app W := by
    rw [← ht']
    simp only [Iso.conjAut_hom, Iso.conj_apply_asHom, NatTrans.comp_app,
      Category.assoc, t.hom_inv_id_app, Category.comp_id]
    rfl
  let w' := t.inv.app W w
  have hw' : r.asIso.hom.app W w' = (fiber b).map δ w' :=
    (ConcreteCategory.congr_hom hc w).symm.trans
      ((congrArg (t.inv.app W) hw).trans (ConcreteCategory.congr_hom (t.inv.naturality δ) w))
  refine ⟨κ, hκ, aκ, hsep, hclosed, (fiberObjEquivHom b W w').left,
    Over.w (fiberObjEquivHom b W w'), ?_⟩
  have hy := congrArg (fun a => (fiberObjEquivHom b W a).left) hw'
  dsimp only [b, r] at hy
  rw [← fiberObjEquivHom_naturality, fieldSourceAbsoluteGaloisHom_apply_toAut,
    fundamentalGroupHom_field_fiberLift] at hy
  exact hy.symm

end AlgebraicGeometry.FiniteEtale
