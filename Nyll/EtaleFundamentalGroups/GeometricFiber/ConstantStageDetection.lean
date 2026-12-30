/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FiniteSetDetection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticScalarPreimage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionPointedConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence
public import Mathlib.FieldTheory.KrullTopology
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient

/-! # Detection of geometric abelianization at finite constant stages -/

public section

universe u

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable (k L : Type u) [Field k] [Finite k] [Field L] [Algebra k L] [IsSepClosure k L]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [ConnectedSpace ↑(Limits.pullback (ξ k L) f)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ Limits.pullback (ξ k L) f)

/-- A single finite extension of the constants separates all classes of any
prescribed finite subset of the geometric abelianization. -/
theorem exists_constantStage_injOn_abelianization
    (s : Set (TopologicalAbelianization π₁ᵉᵗ(η))) (hs : s.Finite) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧
      let v := fundamentalGroupHom (separableConstantPullbackMap k E L f) η
      Function.Injective v ∧ v.toMonoidHom.range.Normal ∧
        Set.InjOn (TopologicalAbelianization.map v) s := by
  have : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let t := Limits.pullback.snd (ξ k L) f
  let x := η ≫ t
  let u := fundamentalGroupHom t η
  let π := arithmeticFundamentalGroupHom k L f x
  obtain ⟨hu, hπ, hex⟩ := arithmetic_exactSequence_of_isSepClosure k L X f η
  obtain ⟨U, hU⟩ := exists_openNormal_injOn_abelianization u π hu hπ hex s hs
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff k L (U : Set Gal(L/k))).mp
    (U.toOpenSubgroup.isOpen.mem_nhds U.one_mem)
  refine ⟨E, hE, ?_⟩
  intro v
  let i := separableConstantPullbackMap k E L f
  let j := Limits.pullback.snd (ξ k E) f
  let y := η ≫ i
  have hij : i ≫ j = t := separableConstantPullbackMap_snd k E L f
  have hp : y ≫ j = x := (Category.assoc η i j).trans (congrArg (η ≫ ·) hij)
  have : Finite E := Module.finite_of_finite k
  let F := pointedFundamentalGroupHom j y x hp
  have hF : Function.Injective F := pointedFundamentalGroupHom_injective (mk j) y x hp
  have hv (d) : F (v d) = u d :=
    (pointedFundamentalGroupHom_apply j y x hp _).trans
      (fundamentalGroupHom_comp_of_eq i j t hij.symm η _ d)
  have hr : v.toMonoidHom.range = (π.comp F).toMonoidHom.ker := by
    ext z
    change (∃ d, v d = z) ↔ F z ∈ π.toMonoidHom.ker
    rw [hex]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d, (hv d).symm⟩
    · rintro ⟨d, hd⟩
      exact ⟨d, hF ((hv d).trans hd)⟩
  refine ⟨fun a b h ↦ hu ((hv a).symm.trans ((congrArg F h).trans (hv b))),
    hr.symm ▸ inferInstance, hU v F hv ?_⟩
  intro z
  have : IsSepClosure E L :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E L⟩
  let c := Limits.pullback.fst (ξ k E) f
  obtain ⟨α, hα⟩ := arithmeticFundamentalGroupHom_fieldExtension_pointed_conjugate k E L
    f c j Limits.pullback.condition.symm y x hp
  have hz : (arithmeticFundamentalGroupHom E L c y z).restrictScalars k ∈ E.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun a ha ↦
      (arithmeticFundamentalGroupHom E L c y z).commutes ⟨a, ha⟩
  rw [hα, GaloisCohomology.galois_conjugation_eq_of_finite_base k L] at hz
  exact hEU hz

/-- The finite constant stages jointly detect the geometric abelianization. -/
theorem geometric_abelianization_eq_of_forall_constantStages
    (a b : TopologicalAbelianization π₁ᵉᵗ(η))
    (hab : ∀ (E : IntermediateField k L) [FiniteDimensional k E],
      let v := fundamentalGroupHom (separableConstantPullbackMap k E L f) η
      TopologicalAbelianization.map v a = TopologicalAbelianization.map v b) : a = b := by
  obtain ⟨E, _, _, _, hi⟩ := exists_constantStage_injOn_abelianization k L f η
    {a, b} ((Set.finite_singleton b).insert a)
  exact hi (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton b)) (hab E)

end AlgebraicGeometry.FiniteEtale
