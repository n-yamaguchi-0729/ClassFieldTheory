/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDifferential
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # The source of the coniveau differential of an integral curve

Dimension is the height of the generic point for the specialization
order. If this is one, then the direct sum of the terms at points
with one-dimensional closure has just the generic summand. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum
open MilnorSupport RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (hd : height (genericPoint X) = 1)

local notation "η" => genericPoint X

theorem topologicalKrullDim_eq_height_generic (X : Scheme.{u}) [IsIntegral X] :
    topologicalKrullDim X = height (genericPoint X) := by
  rw [topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_iSup_height_of_nonempty]
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (le_antisymm
    (iSup_le fun y : X => height_mono (show y ≤ genericPoint X from
      (genericPoint_spec X).specializes trivial)) (le_iSup height (genericPoint X)))

include hd in
theorem curve_dimension : topologicalKrullDim X ≤ ((0 + 1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_height_generic, hd]
  exact le_rfl

theorem PointOne.eq_genericOne (p : PointOne X) : p = genericOne hd := by
  apply Subtype.ext
  change p.val = genericPoint X
  have h : p.val ≤ genericPoint X := (genericPoint_spec X).specializes trivial
  by_contra he
  have h' : p.val < genericPoint X :=
    ⟨h, fun e => he ((show p.val ⤳ genericPoint X from e).antisymm h).eq⟩
  have hlt := height_strictMono h' (by rw [p.property]; exact ENat.one_lt_top)
  rw [p.property, hd] at hlt
  exact lt_irrefl _ hlt

variable (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})

open Classical in
theorem curveSource_bijective (n : ℕ) :
    Function.Bijective (DirectSum.of (fun p : PointOne X => PointH F p.val n) (genericOne hd)) := by
  refine ⟨DirectSum.of_injective _, ?_⟩
  intro a
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of p a =>
    obtain rfl : p = genericOne hd := p.eq_genericOne hd
    exact ⟨a, rfl⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

/-- Inclusion of the unique one-dimensional summand. -/
def curveSourceEquiv (n : ℕ) :
    PointH F (η) n ≃+ ⨁ p : PointOne X, PointH F p.val n :=
  AddEquiv.ofBijective _ (curveSource_bijective hd F n)

open Classical in
theorem curveSourceEquiv_apply {n : ℕ} (a : PointH F (η) n) :
    curveSourceEquiv hd F n a =
      DirectSum.of (fun p : PointOne X => PointH F p.val n) (genericOne hd) a := rfl

/-- The last boundary with its single source, on a curve. -/
def curveDifferential [NoetherianSpace X] :
    PointH F (η) 0 →+ ⨁ x : closedPoints X, PointH F x.val 1 :=
  (coniveauDifferential F 0).comp (curveSourceEquiv hd F 0).toAddMonoidHom

theorem curveDifferential_apply [NoetherianSpace X] (a : PointH F (η) 0) :
    curveDifferential hd F a = closedSumLocalEquiv F 1 (pointBoundary F (genericOne hd) 0 a) :=
  coniveauDifferential_of (genericOne hd) a

theorem curveDifferential_range [NoetherianSpace X] :
    (curveDifferential hd F).range = (coniveauDifferential F 0).range := by
  rw [curveDifferential, AddMonoidHom.range_comp,
    AddMonoidHom.range_eq_top_of_surjective (curveSourceEquiv hd F 0).toAddMonoidHom
      (curveSourceEquiv hd F 0).surjective,
    AddSubgroup.map_top]

variable [IsNoetherian X]

/-- The generic-to-closed presentation of first cohomology on a curve. -/
def curveCohomologyEquiv :
    ((⨁ x : closedPoints X, PointH F x.val 1) ⧸ (curveDifferential hd F).range) ≃+
      Sheaf.H.{u + 1} F 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (curveDifferential_range hd F)).trans
    (coniveauEquiv (n := 0) (curve_dimension hd) F)

theorem curveCohomologyEquiv_mk (a : ⨁ x : closedPoints X, PointH F x.val 1) :
    curveCohomologyEquiv hd F (QuotientAddGroup.mk a) = localToGlobal F 1 a := rfl

theorem curveCohomologyEquiv_symm_localToGlobal
    (a : ⨁ x : closedPoints X, PointH F x.val 1) :
    (curveCohomologyEquiv hd F).symm (localToGlobal F 1 a) = QuotientAddGroup.mk a :=
  (curveCohomologyEquiv hd F).symm_apply_apply (QuotientAddGroup.mk a)

end AlgebraicGeometry.Scheme.Nisnevich
