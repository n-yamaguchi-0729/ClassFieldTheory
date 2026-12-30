/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenChart
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenLocalization

/-! # Germs of a global divisor, intrinsically in a local ring -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    (I : Modulus V) (hV : (V : Set X).Nonempty)
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p] [IsPreimmersion p]

local notation "F" => divisorSheaf p I.val
local notation "P" => scalarDivisor p I.val (baseObject X)

omit [IsIntegral X] [IsPreimmersion p] in
private theorem chart_normal_form (R : Type u) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (e : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j = p)
    (A : Ideal R) (hA : A ≠ ⊥) (hI : I.val.comap j = specIdealSheafOrderIso R A)
    (z : PrimeSpectrum R) [z.asIdeal.IsMaximal] (hz : z.asIdeal ≠ ⊥)
    (B : Type u) [CommRing B] [Algebra R B] [IsLocalization.AtPrime B z.asIdeal]
    [Algebra B K] [IsScalarTower R B K] :
    (∀ D : globalDivisors p I.val, ∃ a : Additive Kˣ, AgreeAtPoint F (j z) D (P a)) ∧
    (∀ a : Additive Kˣ, AgreeAtPoint F (j z) (P a) 0 ↔
      ∃ c : Bˣ, algebraMap B K c.val = a.toMul.val ∧ c.val - 1 ∈ A.map (algebraMap R B)) := by
  subst p
  exact ⟨exists_representative R j K _ A hA hI z.asIdeal hz,
    scalar_zero_iff_atPrime R j K _ A hA hI z.asIdeal hz B⟩

variable {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]

local notation "R" => X.presheaf.obj (op U)

omit [Nonempty U] in
include hV in
theorem chart_ideal_ne_bot (x : U) : I.val.ideal ⟨U, hU⟩ ≠ ⊥ := by
  intro h
  apply I.stalkIdeal_ne_bot hV x.val
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_ideal I.val _ ⟨U, hU⟩ x.property, h, Ideal.map_bot]

theorem primeIdealOf_ne_bot (x : U) (hx : x.val ≠ genericPoint X) :
    (hU.primeIdealOf x).asIdeal ≠ ⊥ := by
  intro h
  have he : hU.primeIdealOf x = genericPoint (Spec R) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext h
  apply hx
  exact (hU.fromSpec_primeIdealOf x).symm.trans ((congrArg hU.fromSpec he).trans
    (genericPoint_eq_of_isOpenImmersion hU.fromSpec))

include hV hU in
/-- At a closed point of a Dedekind chart, every divisor germ comes
from a scalar. Its kernel consists of the local congruence units. -/
theorem chart_germs [IsDedekindDomain (X.presheaf.obj (op U))] (x : U)
    (hc : IsClosed {x.val}) (hx : x.val ≠ genericPoint X) :
    let _ := genericFieldSourceStalkAlgebra p x.val
    (∀ D : globalDivisors p I.val, ∃ a : Additive Kˣ, AgreeAtPoint F x.val D (P a)) ∧
    (∀ a : Additive Kˣ, AgreeAtPoint F x.val (P a) 0 ↔
      ∃ c : (X.presheaf.stalk x.val : Type u)ˣ,
        algebraMap (X.presheaf.stalk x.val) K c.val = a.toMul.val ∧
        c.val - 1 ∈ I.val.stalkIdeal x.val) := by
  let _ := genericFieldSourceStalkAlgebra p x.val
  let _ := chartAlgebra (U := U) p
  have := chart_fraction hU p
  have := chart_tower p x
  have := hU.primeIdealOf_isMaximal_of_isClosed x hc
  have := hU.isLocalization_stalk x
  have h := chart_normal_form I p R hU.fromSpec (chart_map hU p)
    _ (chart_ideal_ne_bot I hV hU x) (comap_chart hU _) _ (primeIdealOf_ne_bot hU x hx)
    (X.presheaf.stalk x.val)
  rw [hU.fromSpec_primeIdealOf] at h
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_ideal I.val _ ⟨U, hU⟩ x.property]
  exact h

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
