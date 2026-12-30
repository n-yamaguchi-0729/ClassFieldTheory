/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeField
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranches

/-! # The modulus on a punctured neighbourhood

A branch is in the boundary exactly when its height-one prime
contains the defining ideal at the centre. Specializing the ideal
and transporting through the stalk identification amounts to
ordinary localization at the prime. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

variable (I : X.IdealSheafData) (x : X) (p : HeightOnePrime (X.presheaf.stalk x))

local notation "R" => X.presheaf.stalk x
local notation "q" => pointOfHeightOnePrime p
local notation "J" => I.stalkIdeal x

theorem mem_support_iff : (q) ∈ I.support ↔ (J) ≤ p.val.asIdeal :=
  I.mem_support_fromSpecStalk_iff_stalkIdeal_le x p.val

theorem stalkIdeal_specializes {y : X} (h : y ⤳ x) :
    (J).map (X.presheaf.stalkSpecializes h).hom = I.stalkIdeal y := by
  let f := X.affineCover.f (X.affineCover.idx x)
  let U := f.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange f
  have hx : x ∈ U := X.affineCover.covers x
  have hy : y ∈ U := h.mem_open U.isOpen hx
  rw [I.stalkIdeal_eq_map_ideal x ⟨U, hU⟩ hx, I.stalkIdeal_eq_map_ideal y ⟨U, hU⟩ hy,
    Ideal.map_map]
  exact congrArg (fun g => (I.ideal ⟨U, hU⟩).map g)
    (RingHom.ext (fun a => X.presheaf.germ_stalkSpecializes_apply hx h a))

theorem map_stalkIdeal :
    (I.stalkIdeal (q)).map (stalkPrimeEquiv x p).toRingHom =
      (J).map (algebraMap (R) (At p)) := by
  rw [← stalkIdeal_specializes I x (pointOfHeightOnePrime_specializes p), Ideal.map_map]
  exact congrArg (fun g => (J).map g) (RingHom.ext (stalkPrimeEquiv_specializes x p))

theorem map_stalkIdeal_symm :
    ((J).map (algebraMap (R) (At p))).map (stalkPrimeEquiv x p).symm.toRingHom =
      I.stalkIdeal (q) := by
  rw [← map_stalkIdeal, Ideal.map_map]
  have he : (stalkPrimeEquiv x p).symm.toRingHom.comp (stalkPrimeEquiv x p).toRingHom =
      RingHom.id _ := RingHom.ext (stalkPrimeEquiv x p).symm_apply_apply
  rw [he, Ideal.map_id]

variable [IsIntegral X]

theorem stalkFieldEquiv_symm_commutes (a : At p) :
    (functionFieldEquivFractionRing x).symm (algebraMap (At p) (FractionRing (R)) a) =
      algebraMap (X.presheaf.stalk (q)) X.functionField ((stalkPrimeEquiv x p).symm a) := by
  apply (functionFieldEquivFractionRing x).injective
  rw [AlgEquiv.apply_symm_apply, stalkFieldEquiv_commutes, RingEquiv.apply_symm_apply]

theorem mem_stalkCongruence_iff (a : K X.functionField 2) :
    a ∈ stalkCongruence I (q) 2 ↔
      stalkFunctionEquiv x a ∈ fractionCongruence (FractionRing (R))
        ((J).map (algebraMap (R) (At p))) 2 := by
  constructor
  · intro h
    rw [← map_stalkIdeal I x p]
    exact map_fractionCongruence_le (stalkPrimeEquiv x p).toRingHom
      (functionFieldEquivFractionRing x).toRingEquiv.toRingHom (stalkFieldEquiv_commutes x p)
      _ _ ⟨a, h, rfl⟩
  · intro h
    rw [stalkCongruence, ← map_stalkIdeal_symm I x p]
    exact map_fractionCongruence_le (stalkPrimeEquiv x p).symm.toRingHom
      (functionFieldEquivFractionRing x).toRingEquiv.symm.toRingHom
      (stalkFieldEquiv_symm_commutes x p) _ _ ⟨_, h, (stalkFunctionEquiv x).symm_apply_apply a⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
