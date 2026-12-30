/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointCoefficients
public import Nyll.SchemeTheory.Nisnevich.FiniteCoefficients
public import Nyll.SchemeTheory.Nisnevich.ClosedPointLocal

/-! # Naturality of the identification at closed points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}}
    {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}

theorem relMap_relH_congr {A B U : X.Opens} (h : A ≤ U) (k : B ≤ U) (e : A = B)
    (a : RelH F h n) :
    relMap t k n (relH_congr F n h k e a) = relH_congr G n h k e (relMap t h n a) := by
  subst B
  rfl

theorem closedPointLocalEquiv_natural (x : closedPoints X) (a : ClosedPointH F x n) :
    pointMap t x.val n (closedPointLocalEquiv F x n a) =
      closedPointLocalEquiv G x n (finiteMap t {x} n a) := by
  have e : punctured {x} = ⊤ ⊓ awayPoint x.val := by rw [punctured_singleton, top_inf_eq]
  have hx : x.val ∈ (⊤ : X.Opens) := trivial
  exact (pointMap_class t hx (n := n)
    (relH_congr F n le_top inf_le_left e a)).trans
      (congrArg (pointClass G x.val hx n) (relMap_relH_congr t le_top inf_le_left e a))

/-- Change coefficients in the local cohomology groups at closed points. -/
def localSumMap (n : ℕ) :
    (⨁ x : closedPoints X, PointH F x.val n) →+ ⨁ x : closedPoints X, PointH G x.val n :=
  DirectSum.map fun x : closedPoints X => pointMap t x.val n

open Classical in
theorem localSumMap_of (x : closedPoints X) (a : PointH F x.val n) :
    localSumMap t n (DirectSum.of (fun y : closedPoints X => PointH F y.val n) x a) =
      DirectSum.of (fun y : closedPoints X => PointH G y.val n) x (pointMap t x.val n a) :=
  DirectSum.map_of (fun y : closedPoints X => pointMap t y.val n) x a

open Classical in
theorem closedSumLocalEquiv_pointIn (x : closedPoints X) (a : ClosedPointH F x n) :
    closedSumLocalEquiv F n (pointIn F x n a) =
      DirectSum.of (fun y : closedPoints X => PointH F y.val n) x (closedPointLocalEquiv F x n a) :=
  DirectSum.map_of (fun y : closedPoints X => (closedPointLocalEquiv F y n).toAddMonoidHom) x a

theorem closedSumLocalEquiv_natural (a : ClosedSum F n) :
    localSumMap t n (closedSumLocalEquiv F n a) =
      closedSumLocalEquiv G n (closedSumMap t n a) := by
  classical
  obtain ⟨S, b, rfl⟩ := exists_fromFinite a
  have he : ((localSumMap t n).comp (closedSumLocalEquiv F n).toAddMonoidHom).comp
      (fromFinite F S n) =
      ((closedSumLocalEquiv G n).toAddMonoidHom.comp (closedSumMap t n)).comp
        (fromFinite F S n) := by
    apply finiteSupport_ext
    intro x hx c
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, fromFinite_pointSupport,
      closedSumMap_pointIn, closedSumLocalEquiv_pointIn, localSumMap_of,
      closedPointLocalEquiv_natural]
  exact DFunLike.congr_fun he b

theorem closedSumLocalEquiv_symm_natural (a : ⨁ x : closedPoints X, PointH F x.val n) :
    closedSumMap t n ((closedSumLocalEquiv F n).symm a) =
      (closedSumLocalEquiv G n).symm (localSumMap t n a) := by
  apply (closedSumLocalEquiv G n).eq_symm_apply.mpr
  rw [← closedSumLocalEquiv_natural, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich
