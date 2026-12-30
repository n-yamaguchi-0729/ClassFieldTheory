/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenPrincipal
public import Nyll.SchemeTheory.Nisnevich.FieldGerms

/-! # Nisnevich germs of a rational divisor in an open neighbourhood -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ Y)
    {V W : Y.Etale}

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    [IsSchemeTheoreticallyDominant (p ≫ j)] [QuasiCompact (p ≫ j)]
    (I : X.IdealSheafData)

theorem principal_eq_iff_open (V : Y.Etale)
    (s t : (rationalUnits (p ≫ j)).obj.obj (op (test j V))) :
    (principal (p ≫ j) I).hom.app (op (test j V)) s =
      (principal (p ≫ j) I).hom.app (op (test j V)) t ↔
    (principal p (I.comap j)).hom.app (op V) (units j p V s) =
      (principal p (I.comap j)).hom.app (op V) (units j p V t) := by
  have h := principal_zero_iff_open j p I V (s - t)
  rwa [map_sub, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at h

theorem agreeAt_of_open {L : Type u} [Field L] (x : Spec (.of L) ⟶ V.left)
    (s t : (rationalUnits (p ≫ j)).obj.obj (op (test j V)))
    (h : AgreeAt (divisorSheaf p (I.comap j)) x
      ((principal p (I.comap j)).hom.app (op V) (units j p V s))
      ((principal p (I.comap j)).hom.app (op V) (units j p V t))) :
    AgreeAt (divisorSheaf (p ≫ j) I) (U := test j V) x
      ((principal (p ≫ j) I).hom.app (op (test j V)) s)
      ((principal (p ≫ j) I).hom.app (op (test j V)) t) := by
  obtain ⟨W, f, y, hy, he⟩ := h
  refine ⟨test j W, testMap j f, y, hy, ?_⟩
  rw [← NatTrans.naturality_apply (principal (p ≫ j) I).hom,
    ← NatTrans.naturality_apply (principal (p ≫ j) I).hom,
    principal_eq_iff_open, units_map, units_map,
    NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact he

/-- Agreement with a scalar on the open scheme suffices. -/
theorem agreeAt_scalar_of_open {L : Type u} [Field L] (x : Spec (.of L) ⟶ V.left)
    (s : (rationalUnits (p ≫ j)).obj.obj (op (test j V))) (a : Additive Kˣ)
    (h : AgreeAt (divisorSheaf p (I.comap j)) x
      ((principal p (I.comap j)).hom.app (op V) (units j p V s))
      (scalarDivisor p (I.comap j) V a)) :
    AgreeAt (divisorSheaf (p ≫ j) I) (U := test j V) x
      ((principal (p ≫ j) I).hom.app (op (test j V)) s)
      (scalarDivisor (p ≫ j) I (test j V) a) := by
  apply agreeAt_of_open j p I x s (rationalSection (p ≫ j) (test j V) a)
  rw [units_scalar]
  exact h

theorem scalar_zero_iff_open (V : Y.Etale) (a : Additive Kˣ) :
    scalarDivisor (p ≫ j) I (test j V) a = 0 ↔ scalarDivisor p (I.comap j) V a = 0 := by
  have h := principal_zero_iff_open j p I V (rationalSection (p ≫ j) (test j V) a)
  rw [units_scalar] at h
  exact h

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
