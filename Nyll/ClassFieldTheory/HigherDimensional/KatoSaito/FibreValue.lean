/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.AffineCongruence

/-! # Evaluating generic sections in the ring of the fibre -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {Y : Scheme.{u}}

variable (p : Y ⟶ X) {V W : X.Etale}

/-- The underlying function of a section of the direct image of units. -/
def fibreValue (V : X.Etale) (s : (rationalUnits p).obj.obj (op V)) :
    Γ(pullback V.hom p, ⊤) :=
  (unitSections ((smallEtaleBaseChange p).obj V) s).toMul.val

theorem fibreValue_add (s t : (rationalUnits p).obj.obj (op V)) :
    fibreValue p V (s + t) = fibreValue p V s * fibreValue p V t := rfl

theorem fibreValue_sub_mul (s t : (rationalUnits p).obj.obj (op V)) :
    fibreValue p V (s - t) * fibreValue p V t = fibreValue p V s := by
  rw [← fibreValue_add, sub_add_cancel]

theorem fibreValue_isUnit (s : (rationalUnits p).obj.obj (op V)) :
    IsUnit (fibreValue p V s) :=
  (unitSections ((smallEtaleBaseChange p).obj V) s).toMul.isUnit

/-- A relation between a generic section and a fraction persists
after pulling back to a test scheme. -/
theorem fibreValue_fraction_map (f : W ⟶ V) (s : (rationalUnits p).obj.obj (op V))
    (a b : Γ(V.left, ⊤))
    (h : fibreValue p V s * (pullback.fst V.hom p).appTop b =
      (pullback.fst V.hom p).appTop a) :
    fibreValue p W ((rationalUnits p).obj.map f.op s) *
        (pullback.fst W.hom p).appTop (f.left.appTop b) =
      (pullback.fst W.hom p).appTop (f.left.appTop a) := by
  let k : pullback W.hom p ⟶ pullback V.hom p := ((smallEtaleBaseChange p).map f).left
  have hk : k ≫ pullback.fst V.hom p = pullback.fst W.hom p ≫ f.left :=
    pullback.lift_fst _ _ _
  have he (z : Γ(V.left, ⊤)) :
      (pullback.fst W.hom p).appTop (f.left.appTop z) =
        k.appTop ((pullback.fst V.hom p).appTop z) := by
    have eq := congrArg (fun l : pullback W.hom p ⟶ V.left => l.appTop) hk.symm
    exact ConcreteCategory.congr_hom
      ((Scheme.Hom.comp_appTop (pullback.fst W.hom p) f.left).symm.trans
        (eq.trans (Scheme.Hom.comp_appTop k (pullback.fst V.hom p)))) z
  rw [he, he]
  exact (map_mul k.appTop.hom (fibreValue p V s) ((pullback.fst V.hom p).appTop b)).symm.trans
    (congrArg k.appTop h)

theorem principal_eq_zero_of_unit_fraction
    [IsAffine X] [IsSchemeTheoreticallyDominant p] [QuasiCompact p] (I : X.IdealSheafData)
    [IsAffine V.left] (s : (rationalUnits p).obj.obj (op V))
    (a b : Γ(V.left, ⊤)) (ha : IsUnit a) (hb : IsUnit b)
    (hc : a - b ∈ (I.ideal ⟨⊤, isAffineOpen_top X⟩).map V.hom.appTop.hom)
    (he : fibreValue p V s * (pullback.fst V.hom p).appTop b =
      (pullback.fst V.hom p).appTop a) : (principal p I).hom.app (op V) s = 0 := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  apply (principal_eq_zero_iff_affine p I V s).mpr
  refine ⟨u * v⁻¹, ?_, ?_⟩
  · let f := (pullback.fst V.hom p).appTop.hom
    change f (u.val * (v⁻¹).val) = fibreValue p V s
    apply (v.isUnit.map f).mul_right_cancel
    rw [← map_mul, mul_assoc, show (v⁻¹).val * v.val = 1 from v.inv_val, mul_one]
    exact he.symm
  · have h := Ideal.mul_mem_right v.inv _ hc
    rw [sub_mul, v.val_inv] at h
    exact h

end HigherDimensionalClassFieldTheory.KatoSaito
