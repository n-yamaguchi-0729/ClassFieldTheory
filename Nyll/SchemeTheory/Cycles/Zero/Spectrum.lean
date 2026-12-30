/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # The degree on the spectrum of a field -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- The closed point is a generator and the degree is its coordinate,
also over an infinite field. -/
theorem degree_bijective_spec : Function.Bijective (degree (𝟙 S)) := by
  let x : closedPoints S :=
    ⟨IsLocalRing.closedPoint k, IsLocalRing.isClosed_singleton_closedPoint k⟩
  let a := classOf (𝟙 S) (ZeroCycle.point x)
  let g := zmultiplesHom (ChowZero (𝟙 S)) a
  have ha : degree (𝟙 S) a = 1 := by
    dsimp only [a]
    rw [degree_classOf, ZeroCycle.degree_point, Scheme.Hom.residueDegree_id,
      Int.natCast_one]
  have h : g.comp (degree (𝟙 S)) = AddMonoidHom.id _ := by
    apply hom_ext
    intro y
    rw [Subsingleton.elim y x]
    change g (degree (𝟙 S) a) = a
    rw [ha, show g 1 = _ from zmultiplesHom_apply _ _ _, one_zsmul]
  refine ⟨Function.LeftInverse.injective (g := g) (fun b ↦ DFunLike.congr_fun h b), ?_⟩
  intro n
  exact ⟨n • a, by rw [map_zsmul, ha, zsmul_eq_mul, mul_one, Int.cast_id]⟩

end AlgebraicGeometry.ChowZero
