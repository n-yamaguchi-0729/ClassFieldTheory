/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedSum
public import Nyll.SchemeTheory.Nisnevich.PointCohomology

/-! # Local and global supports at closed points

Restriction to the direct limit of neighbourhoods is an isomorphism
for a closed point, by excision on every neighbourhood. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

/-- Transport between equal supports. -/
def relH_congr (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) (h : A ≤ U) (k : B ≤ U) (e : A = B) : RelH F h n ≃+ RelH F k n := by
  subst B
  exact AddEquiv.refl _

private theorem closedPoint_cover (x : closedPoints X) (hx : x.val ∈ U) :
    ⊤ ≤ U ⊔ awayPoint x.val := by
  intro z _
  by_cases he : x.val = z
  · exact Or.inl (he ▸ hx)
  exact Or.inr ((mem_awayPoint _ _).mpr
    fun h => he (Set.mem_singleton_iff.mp ((mem_closedPoints_iff.mp x.property).closure_subset
      h.mem_closure)).symm)

theorem pointClass_bijective_of_closed (x : closedPoints X)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (pointClass F x.val (show x.val ∈ (⊤ : X.Opens) from trivial) n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨V, hv, i, hi⟩ := (pointClass_eq_zero_iff _ a).mp ha
    apply (closureRes_bijective x.val i (closedPoint_cover x hv) F n).injective
    rw [hi, map_zero]
  intro c
  obtain ⟨V, hv, b, rfl⟩ := exists_pointClass c
  obtain ⟨a, ha⟩ := (closureRes_bijective x.val le_top
    (closedPoint_cover x hv) F n).surjective b
  exact ⟨a, (pointClass_res hv le_top a).symm.trans (congrArg (pointClass F x.val hv n) ha)⟩

/-- The supported group of a closed point agrees with its local group
defined by a direct limit. -/
def closedPointLocalEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : closedPoints X) (n : ℕ) : ClosedPointH F x n ≃+ PointH F x.val n :=
  (relH_congr F n (le_top : punctured {x} ≤ ⊤)
    (inf_le_left : ⊤ ⊓ awayPoint x.val ≤ ⊤)
    (by rw [punctured_singleton, top_inf_eq])).trans
    (AddEquiv.ofBijective _ (pointClass_bijective_of_closed x F n))

/-- The closed-point term written entirely in local cohomology. -/
def closedSumLocalEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : ClosedSum F n ≃+ ⨁ x : closedPoints X, PointH F x.val n :=
  DirectSum.congrAddEquiv (fun x => closedPointLocalEquiv F x n)

end AlgebraicGeometry.Scheme.Nisnevich
