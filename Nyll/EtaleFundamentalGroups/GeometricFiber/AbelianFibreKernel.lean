/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFibreImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricConstantRange
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-! # The kernel of a proper family on arithmetic abelianizations -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} [ConnectedSpace S] (f : X ⟶ S)
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (z : Spec (.of Ω) ⟶ X) (b : Spec (.of Λ) ⟶ S)

local notation "Ab" => TopologicalAbelianization.mk
local notation "r" => abelianFundamentalGroupHom z f b

/-- Right exactness on the abelianized groups, for arbitrary base points. -/
theorem abelianFundamentalGroupHom_ker_of_surjective
    (h : Function.Surjective (fundamentalGroupHom f z)) :
    (r).toMonoidHom.ker =
      (fundamentalGroupHom f z).toMonoidHom.ker.map (Ab _) := by
  rw [← TopologicalAbelianization.ker_map_of_surjective _ h]
  ext a
  exact map_eq_one_iff (abelianBasePoint (z ≫ f) b) (abelianBasePoint (z ≫ f) b).injective

variable [ConnectedSpace X] [IsProper f] [Smooth f] [GeometricallyConnected f]
    {k : Type u} [Field k] [Finite k] (w : Spec (.of k) ⟶ S)
    (q : T ⟶ Spec (.of k)) (i : T ⟶ X) (hi : IsPullback i q f w)
    [CompactSpace T] [QuasiSeparatedSpace T] [GeometricallyConnected q]

local notation "K" => AlgebraicClosure k
local notation "u₀" => Spec.algebraMap k K
local notation "j" => Limits.pullback.snd u₀ q

include hi in
/-- In a proper smooth family with geometrically connected fibres the
abelian kernel is covered by the arithmetic degree-zero group of any
finite-field fibre. -/
theorem abelianFundamentalGroupHom_ker_le_fibre
    (y : GeometricPoint (Limits.pullback u₀ q)) :
    (r).toMonoidHom.ker ≤
      (abelianArithmetic k K q (y.hom ≫ j)).toMonoidHom.ker.map
        (abelianFundamentalGroupHom (y.hom ≫ j) i z).toMonoidHom := by
  have : ConnectedSpace ↑(Limits.pullback u₀ q) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst u₀ q)
  let t := (nonempty_fiber_iso ((y.hom ≫ j) ≫ i) z).some
  obtain ⟨-, -, ha⟩ := arithmetic_exactSequence_of_isSepClosure k K T q y.hom
  have := geometricallyReduced_of_smooth f
  have he := arithmetic_fibre_geometric_range_after_path f w q i hi u₀ y z t
  rw [abelianFundamentalGroupHom_ker_of_surjective _ _ _
    (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f z), ← he]
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  refine ⟨Ab _ (fundamentalGroupHom j y.hom g), ?_,
    abelianFundamentalGroupHom_mk (y.hom ≫ j) i z t _⟩
  change abelianArithmetic k K q (y.hom ≫ j) (Ab _ (fundamentalGroupHom j y.hom g)) = 1
  rw [abelianArithmetic_mk]
  change fundamentalGroupHom j y.hom g ∈
    (arithmeticFundamentalGroupHom k K q (y.hom ≫ j)).toMonoidHom.ker
  rw [ha]
  exact ⟨g, rfl⟩

include w q i hi in
/-- Finiteness for a single arithmetic fibre suffices. -/
theorem finite_abelianFundamentalGroupHom_ker_of_fibre
    (hf : ∀ {L : Type u} [Field L] [IsSepClosed L] (a : Spec (.of L) ⟶ T),
      Finite (abelianArithmetic k K q a).toMonoidHom.ker) :
    Finite (r).toMonoidHom.ker := by
  have : ConnectedSpace ↑(Limits.pullback u₀ q) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst u₀ q)
  let y := (Limits.pullback u₀ q).algClosedPoint (Classical.arbitrary _)
  have h := abelianFundamentalGroupHom_ker_le_fibre f z b w q i hi y
  exact Set.Finite.to_subtype ((Set.Finite.image _
    (Set.finite_coe_iff.mp (hf (y.hom ≫ j)))).subset h)

end AlgebraicGeometry.FiniteEtale
