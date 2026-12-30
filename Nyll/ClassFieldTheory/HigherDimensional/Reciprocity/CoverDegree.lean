/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverDegree

/-! # The index of the closed reciprocity image -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k l Ω Ω' : Type u} [Field k] [Finite k] [Field l] [Finite l]
    [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (x : Spec (.of Ω) ⟶ X)
    (q : Y ⟶ Spec (.of l)) [IsProper q] (y : Spec (.of Ω') ⟶ Y)

local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p x)
local notation "σ" => AddMonoidHom.toMultiplicativeLeft (reciprocity q y)

/-- A morphism preserves the closures of the reciprocity images. The two
proper schemes may have different finite fields of definition. -/
theorem mapsTo_reciprocity_closure (f : Y ⟶ X) [LocallyOfFiniteType f] :
    Set.MapsTo (abelianFundamentalGroupHom y f x) (closure (Set.range σ))
      (closure (Set.range ρ)) := by
  apply Set.MapsTo.closure _ (abelianFundamentalGroupHom y f x).continuous
  have := LocallyOfFiniteType.jacobsonSpace p
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := ChowZero.classOf_surjective q a.toAdd
  refine ⟨Multiplicative.ofAdd (ChowZero.classOf p (ZeroCycle.push f b)), ?_⟩
  change (reciprocity p x (ChowZero.classOf p (ZeroCycle.push f b))).toMul =
    abelianFundamentalGroupHom y f x (reciprocity q y a.toAdd).toMul
  rw [← hb, reciprocity_classOf, reciprocity_classOf, artin_push q y p x f]

/-- If reciprocity is dense on a connected finite étale cover, the closed
image downstairs has index dividing the rank of this cover. -/
theorem reciprocity_index_dvd_finrank (f : Y ⟶ X) [IsFiniteEtale f]
    (hd : DenseRange σ) :
    (ρ).range.topologicalClosure.index ∣ f.finrank ((y ≫ f) (IsLocalRing.closedPoint Ω')) := by
  have h : (abelianFundamentalGroupHom y f x).toMonoidHom.range ≤
      (ρ).range.topologicalClosure := by
    rintro _ ⟨a, rfl⟩
    exact mapsTo_reciprocity_closure p x q y f (hd a)
  exact dvd_trans (Subgroup.index_dvd_of_le h)
    (abelianFundamentalGroupHom_index_dvd_finrank y f x)

/-- A numerical criterion for density. In particular it suffices to bound
the index using two connected covers of coprime ranks. -/
theorem reciprocity_denseRange_of_index_dvd_coprime {m n : ℕ} (hc : Nat.Coprime m n)
    (hm : (ρ).range.topologicalClosure.index ∣ m)
    (hn : (ρ).range.topologicalClosure.index ∣ n) :
    DenseRange ρ := by
  have ht : (ρ).range.topologicalClosure = ⊤ :=
    Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_coprimes hc hm hn)
  intro a
  change a ∈ (ρ).range.topologicalClosure
  rw [ht]
  exact Subgroup.mem_top _

end HigherDimensionalClassFieldTheory
