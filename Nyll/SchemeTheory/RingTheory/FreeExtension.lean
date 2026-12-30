/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.FreeLocalization
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # A smooth equivariant extension with free geometric action -/

@[expose] public section

noncomputable section

universe u

namespace MulSemiringAction

variable {G R L : Type u} [Group G] [CommRing R] [Field L] [MulSemiringAction G R]
    [MulSemiringAction G L]

open MvPolynomial

/-- Extend a group action to the affine space whose coordinates are
permuted by the regular representation. -/
abbrev regularVariables (G R : Type u) [Group G] [CommRing R] [MulSemiringAction G R] :
    MulSemiringAction G (MvPolynomial G R) := by
  let S := MvPolynomial G R
  let a (g : G) : S →+* S := eval₂Hom (C.comp (toRingHom G R g)) (fun h ↦ X (g * h))
  have ha (g : G) (r : R) : a g (C r) = C (g • r) := eval₂Hom_C _ _ _
  have hv (g h : G) : a g (X h) = X (g * h) := eval₂Hom_X' _ _ _
  have hone : a 1 = RingHom.id S := by
    apply ringHom_ext
    · intro r
      rw [ha, one_smul, RingHom.id_apply]
    · intro h
      rw [hv, one_mul, RingHom.id_apply]
  have hmul (g h : G) : a (g * h) = (a g).comp (a h) := by
    apply ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ha, ha, ha, mul_smul]
    · intro k
      rw [RingHom.comp_apply, hv, hv, hv, mul_assoc]
  exact
    { smul := fun g b ↦ a g b
      one_smul := fun b ↦ DFunLike.congr_fun hone b
      mul_smul := fun g h b ↦ DFunLike.congr_fun (hmul g h) b
      smul_zero := fun g ↦ map_zero (a g)
      smul_add := fun g ↦ map_add (a g)
      smul_one := fun g ↦ map_one (a g)
      smul_mul := fun g ↦ map_mul (a g) }

private theorem exists_free_of_orbit [IsDomain R] [Finite G] (y : R →+* L)
    (hy : ∀ (g : G) r, y (g • r) = g • y r)
    (v : G → R) (hv : ∀ g h : G, g • v h = v (g * h))
    (hl : Function.Injective fun g : G ↦ y (v g)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : MulSemiringAction G S)
      (i : R →+* S) (b : S →+* L),
      i.Smooth ∧ Function.Injective i ∧ HasUnitDifferences G S ∧ b.comp i = y ∧
      (∀ (g : G) r, i (g • r) = g • i r) ∧ ∀ (g : G) s, b (g • s) = g • b s := by
  classical
  let _ := Fintype.ofFinite G
  let D : R := ∏ h ∈ Finset.univ.erase (1 : G), (v h - v (1 : G))
  let d : R := ∏ g : G, g • D
  have hd (g : G) : g • d = d := Finset.smul_prod_perm D g
  have hf (g : G) (hg : g ≠ 1) : ∃ b : R, g • b - b ∣ d := by
    refine ⟨v (1 : G), ?_⟩
    rw [hv, mul_one]
    have hD : D ∣ d := by
      simpa only [one_smul] using
        Finset.dvd_prod_of_mem (fun a : G ↦ a • D) (Finset.mem_univ 1)
    exact dvd_trans (Finset.dvd_prod_of_mem (fun h : G ↦ (v h - v (1 : G) : R))
      (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩)) hD
  have hD : y D ≠ 0 := by
    unfold D
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
    rw [map_sub]
    exact sub_ne_zero.mpr (hl.ne (Finset.ne_of_mem_erase hg))
  have hn : y d ≠ 0 := by
    unfold d
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun g _ ↦ ?_
    rw [hy]
    exact (smul_ne_zero_iff_ne g).mpr hD
  exact exists_free_localization d hd hf y hy hn

/-- A smooth dominant enlargement that makes the action free, preserving
a specified equivariant field-valued point. The open is defined by the
product of all translates of the differences with the identity coordinate. -/
theorem exists_free_extension [IsDomain R] [Finite G] (x : R →+* L)
    (hx : ∀ (g : G) r, x (g • r) = g • x r)
    (l : L) (hl : Function.Injective fun g : G ↦ g • l) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : MulSemiringAction G S)
      (i : R →+* S) (b : S →+* L),
      i.Smooth ∧ Function.Injective i ∧ HasUnitDifferences G S ∧ b.comp i = x ∧
      (∀ (g : G) r, i (g • r) = g • i r) ∧ ∀ (g : G) s, b (g • s) = g • b s := by
  let P := MvPolynomial G R
  let act := regularVariables G R
  let _ : SMul G P := act.toSMul
  let y : P →+* L := eval₂Hom x (fun g ↦ g • l)
  have ha (g : G) (r : R) : g • (C r : P) = C (g • r) :=
    eval₂Hom_C (C.comp (toRingHom G R g)) (fun h ↦ X (g * h)) r
  have hv (g h : G) : g • (X h : P) = X (g * h) :=
    eval₂Hom_X' (C.comp (toRingHom G R g)) (fun h ↦ X (g * h)) h
  have yc (r : R) : y (C r) = x r := eval₂Hom_C _ _ _
  have yx (g : G) : y (X g) = g • l := eval₂Hom_X' _ _ _
  have hy (g : G) (p : P) : y (g • p) = g • y p := by
    have he : y.comp (toRingHom G P g) = (toRingHom G L g).comp y := by
      apply ringHom_ext
      · intro r
        change y (g • C r) = g • y (C r)
        rw [ha, yc, yc, hx]
      · intro h
        change y (g • X h) = g • y (X h)
        rw [hv, yx, yx, mul_smul]
    exact DFunLike.congr_fun he p
  obtain ⟨S, _, _, _, k, b, hk, hki, hu, hb, hke, hbe⟩ :=
    exists_free_of_orbit y hy X hv (fun g h he ↦ hl (by
      change y (X g) = y (X h) at he
      rwa [yx, yx] at he))
  have hc : RingHom.Smooth (C : R →+* P) := RingHom.smooth_algebraMap.mpr {}
  refine ⟨S, _, ‹IsDomain S›, _, k.comp C, b, hc.comp hk, hki.comp (C_injective G R), hu,
    ?_, fun g r ↦ ?_, hbe⟩
  · rw [← RingHom.comp_assoc, hb]
    exact RingHom.ext yc
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← ha, hke]

end MulSemiringAction
