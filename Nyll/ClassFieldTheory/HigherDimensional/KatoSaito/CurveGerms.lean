/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePlaceModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundVerticalStalk
public import Nyll.AlgebraicCurves.Divisors.Modulus.Modulus
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothAffineDedekind

/-! # Divisor germs on a proper curve in the original function field -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

open AlgebraicCurve EtaleFundamentalGroups.Inertia Wiesend.Mixed IsLocalRing

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (I : Modulus j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
local notation "η" => T.fromSpecStalk (genericPoint T) ≫ j

theorem dominant_open_generic : IsSchemeTheoreticallyDominant η :=
  IsSchemeTheoreticallyDominant.of_isDominant _

attribute [local instance] dominant_open_generic

local notation "F" => divisorSheaf η I.val
local notation "P" => scalarDivisor η I.val (baseObject D)
local notation "G" => globalDivisors η I.val

include d in
omit [IsProper d] [IsCurve k (j ≫ d)] in
theorem closedPoint_ne_generic (x : closedPoints D) : x.val ≠ genericPoint D := by
  have h := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  intro he
  rw [he] at h
  exact IsDiscreteValuationRing.not_isField D.functionField (Field.toIsField _)

include d in
omit [IsProper d] [IsCurve k (j ≫ d)] in
theorem stalk_germs (x : closedPoints D) :
    let _ := genericFieldSourceStalkAlgebra η x.val
    (∀ A : G, ∃ a : Additive (K)ˣ, AgreeAtPoint F x.val A (P a)) ∧
    (∀ a : Additive (K)ˣ, AgreeAtPoint F x.val (P a) 0 ↔
      ∃ c : (D.presheaf.stalk x.val : Type u)ˣ,
        algebraMap (D.presheaf.stalk x.val) K c.val = a.toMul.val ∧
        c.val - 1 ∈ I.val.stalkIdeal x.val) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := D) (U := ⊤)
    (x := x.val) (show x.val ∈ (⊤ : D.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have := SmoothOfRelativeDimension.isDedekindDomain_sections d hU
  exact OpenBase.chart_germs I (Set.range_nonempty j) η hU ⟨_, hx⟩
    x.property (closedPoint_ne_generic d x)

theorem vertical_congruentOne_iff (x : closedPoints D) (a : Additive (K)ˣ) :
    let _ : Algebra k K := (baseToFunctionField (j ≫ d)).toAlgebra
    AgreeAtPoint F x.val (P a) 0 ↔
      ((E) x).CongruentOne (curvePlaceModulus d j I ((E) x)) a.toMul.val := by
  intro alg
  let _ := genericFieldSourceStalkAlgebra η x.val
  let e := verticalStalkEquiv d j x
  let n := curvePlaceModulus d j I ((E) x)
  have hm (b : D.presheaf.stalk x.val) : e b ∈ maximalIdeal _ ^ n ↔
      b ∈ I.val.stalkIdeal x.val := by
    rw [curvePlaceModulus_stalk d j I, ← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
    exact (Ideal.mem_comap).symm.trans
      (iff_of_eq (congrArg (b ∈ ·) (Ideal.comap_map_of_bijective e.toRingHom e.bijective)))
  refine ((stalk_germs d j I x).2 a).trans ?_
  constructor
  · rintro ⟨b, hb, hm'⟩
    refine ⟨Units.map e.toMonoidHom b, hb, ?_⟩
    have h := (hm _).mpr hm'
    rw [map_sub, map_one] at h
    exact h
  · rintro ⟨b, hb, hm'⟩
    refine ⟨Units.map e.symm.toMonoidHom b, ?_, (hm _).mp ?_⟩
    · change ((e (e.symm b.val) : (E x).toValuationSubring) : K) = a.toMul.val
      rwa [e.apply_symm_apply]
    · change e (e.symm b.val - 1) ∈ _
      rwa [map_sub, map_one, e.apply_symm_apply]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
