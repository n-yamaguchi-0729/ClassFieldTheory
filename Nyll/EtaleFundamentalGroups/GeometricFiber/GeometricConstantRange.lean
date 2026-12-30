/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianRetraction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality

/-! # The geometric part of the abelianization under extension of constants -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

local notation "Ab" => TopologicalAbelianization.mk

/-- Every element of the geometric part of the abelianization comes from
the geometric fibre over the algebraic closure. The geometric point on the
source need not lie over the one chosen on the target. -/
theorem abelianArithmetic_ker_le_range_geometric
    {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [GeometricallyConnected p] (x : Spec (.of Ω) ⟶ X)
    (η : Spec (.of L) ⟶ Limits.pullback (ξ k(AlgebraicClosure k)) p) :
    (abelianArithmetic k (AlgebraicClosure k) p x).toMonoidHom.ker ≤
      (abelianFundamentalGroupHom η
        (Limits.pullback.snd (ξ k(AlgebraicClosure k)) p) x).toMonoidHom.range := by
  let m := Limits.pullback.snd (ξ k(AlgebraicClosure k)) p
  let a := η ≫ m
  have : ConnectedSpace ↑(Limits.pullback (ξ k(AlgebraicClosure k)) p) :=
    GeometricallyConnected.connectedSpace_of_subsingleton
      (Limits.pullback.fst (ξ k(AlgebraicClosure k)) p)
  obtain ⟨-, -, hex⟩ := arithmetic_exactSequence_of_isSepClosure k (AlgebraicClosure k) X p η
  intro g hg
  obtain ⟨g, rfl⟩ := (abelianFundamentalGroupHom_bijective a (𝟙 X) x).2 g
  have hk : abelianArithmetic k (AlgebraicClosure k) p a g = 1 :=
    (abelianArithmetic_map p a p x (𝟙 X) (Category.id_comp p) g).symm.trans hg
  obtain ⟨u, rfl⟩ := TopologicalAbelianization.surjective_mk _ g
  rw [abelianArithmetic_mk] at hk
  have hu : u ∈ (fundamentalGroupHom m η).toMonoidHom.range := by
    rw [← hex]
    exact hk
  obtain ⟨v, hv⟩ := hu
  have he : abelianFundamentalGroupHom η m a (Ab _ v) = Ab _ u := by
    rw [abelianFundamentalGroupHom_pointed η m a rfl]
    exact congrArg (Ab _) hv
  have hc := abelianFundamentalGroupHom_comp η m a (𝟙 X) x
  rw [Category.comp_id] at hc
  exact ⟨Ab _ v, (DFunLike.congr_fun hc (Ab _ v)).symm.trans
    (congrArg (abelianFundamentalGroupHom a (𝟙 X) x) he)⟩

/-- Extending the finite field of constants leaves the geometric part of
the abelianization in the image, in any chosen pullback square. -/
theorem abelianArithmetic_ker_le_range_of_isPullback
    {k K Ω L : Type u} [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [GeometricallyConnected p] (x : Spec (.of Ω) ⟶ X)
    (q : Y ⟶ Spec (.of K)) (y : Spec (.of L) ⟶ Y)
    (f : Y ⟶ X) (h : IsPullback f q p (ξ k K)) :
    (abelianArithmetic k (AlgebraicClosure k) p x).toMonoidHom.ker ≤
      (abelianFundamentalGroupHom y f x).toMonoidHom.range := by
  have : Module.Finite k K := .of_finite
  let e : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure k) := e.toRingHom.toAlgebra
  have : IsScalarTower k K (AlgebraicClosure k) :=
    .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  let P := Limits.pullback (ξ k(AlgebraicClosure k)) p
  let m := Limits.pullback.snd (ξ k(AlgebraicClosure k)) p
  let t := Limits.pullback.fst (ξ k(AlgebraicClosure k)) p
  have : ConnectedSpace P := GeometricallyConnected.connectedSpace_of_subsingleton t
  have : GeometricallyConnected q :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) h inferInstance
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton q
  let η := (P.algClosedPoint (Classical.arbitrary P)).hom
  let i := h.lift m (t ≫ ξ K (AlgebraicClosure k)) (by
    rw [Category.assoc, fieldGeometricPoint_comp k K (AlgebraicClosure k)]
    exact Limits.pullback.condition.symm)
  have hi : i ≫ f = m := h.lift_fst _ _ _
  have hc := abelianFundamentalGroupHom_comp η i y f x
  rw [hi] at hc
  intro g hg
  obtain ⟨b, hb⟩ := abelianArithmetic_ker_le_range_geometric p x η hg
  exact ⟨abelianFundamentalGroupHom η i y b, (DFunLike.congr_fun hc b).trans hb⟩

end AlgebraicGeometry.FiniteEtale
