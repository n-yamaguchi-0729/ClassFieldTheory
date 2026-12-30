/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormMap
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianLocalNorm
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.OnePlaceNorm

/-! # Simultaneous norm lifting on an open curve

For an integral idèle the components on the interior vanish in the
class group. Lift the remaining components independently on a finite
boundary, preserving the henselian condition whenever it holds. -/

public section

open AlgebraicCurve Filter Topology
open scoped AlgebraicCurve.Place WithZero

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L]
    {I J : Type*} (v : I → Place k K) (w : J → Place k L)

private theorem placeIdele_mem_of_henselian (u : Place k L) (x : u.adicCompletionˣ)
    (hx : (x : u.adicCompletion) ∈ separableClosure L u.adicCompletion) :
    IdeleGroup.placeIdele u x ∈ henselianIdeles w := by
  intro t _
  rw [← IdeleGroup.component_apply]
  by_cases ht : t = u
  · subst t
    rw [IdeleGroup.component_placeIdele_same]
    exact hx
  rw [IdeleGroup.component_placeIdele_of_ne u t x ht]
  exact one_mem _

private theorem div_prod_placeIdele_mem_interior (s : Finset (Place k K))
    (hs : (s : Set (Place k K)) = (Set.range v)ᶜ)
    {a : IdeleGroup k K} (ha : a ∈ IdeleGroup.integralSubgroup) :
    a / (∏ t ∈ s, IdeleGroup.placeIdele t (a t)) ∈ interiorUnits v := by
  let z := ∏ t ∈ s, IdeleGroup.placeIdele t (a t)
  have hz (t : Place k K) (ht : t ∈ s) : z t = a t := by
    change IdeleGroup.component t (∏ u ∈ s, IdeleGroup.placeIdele u (a u)) = a t
    rw [map_prod, Finset.prod_eq_single_of_mem t ht, IdeleGroup.component_placeIdele_same]
    intro u _ hu
    exact IdeleGroup.component_placeIdele_of_ne u t _ hu.symm
  refine ⟨IdeleGroup.integralSubgroup.div_mem ha ?_, fun t ht => ?_⟩
  · intro t
    by_cases ht : t ∈ s
    · change z t ∈ t.adicCompletionIntegers.units
      rw [hz t ht]
      exact ha t
    change IdeleGroup.component t (∏ u ∈ s, IdeleGroup.placeIdele u (a u)) ∈
      t.adicCompletionIntegers.units
    rw [map_prod, Finset.prod_eq_one]
    · exact Subgroup.one_mem _
    intro u hu
    exact IdeleGroup.component_placeIdele_of_ne u t _ (fun h => ht (h.symm ▸ hu))
  · change a t / z t = 1
    have hm : t ∈ (s : Set (Place k K)) := hs.symm ▸ (show t ∈ (Set.range v)ᶜ from ht)
    rw [hz t hm, div_self']

variable [Finite k] [Algebra.EssFiniteType k K] [HasPrincipalDivisors k K]
    [HasPrincipalDivisors k L] (hd : Algebra.trdeg k K = 1)

include hd in
private theorem eventually_lift_one_place [Algebra.IsSeparable K L] (u : Place k K)
    (hu : u ∉ Set.range v) :
    ∀ᶠ a : IdeleGroup k K in 𝓝 1, ∃ b : IdeleGroup k L,
      IdeleGroup.norm (K := K) b = IdeleGroup.placeIdele u (a u) ∧
      (a ∈ henselianIdeles v → b ∈ henselianIdeles w) := by
  obtain ⟨t, rfl⟩ := Place.exists_restrict_eq (M := L) u
  have ht : Tendsto (fun a : IdeleGroup k K => a (t.restrict K)) (𝓝 1) (𝓝 1) :=
    (IdeleGroup.componentContinuous (t.restrict K)).continuous.tendsto 1
  filter_upwards [ht.eventually (eventually_exists_henselian_localNorm hd t)] with a ha
  obtain ⟨x, hx, he⟩ := ha
  refine ⟨IdeleGroup.placeIdele t x, ?_, fun ha' =>
    placeIdele_mem_of_henselian w t x (hx (ha' _ hu))⟩
  rw [IdeleGroup.norm_placeIdele, he]

include hd in
/-- Small idèles are norms modulo interior units. For henselian
idèles, the same lift can be chosen henselian. -/
theorem eventually_lift_openCurveNorm [Algebra.IsSeparable K L]
    (hv : (Set.range v)ᶜ.Finite) :
    ∀ᶠ a : IdeleGroup k K in 𝓝 1, ∃ b : IdeleGroup k L,
      openCurveIdele v (IdeleGroup.norm (K := K) b) = openCurveIdele v a ∧
      (a ∈ henselianIdeles v → b ∈ henselianIdeles w) := by
  classical
  have h1 : ∀ᶠ a : IdeleGroup k K in 𝓝 1, a ∈ IdeleGroup.integralSubgroup :=
    IdeleGroup.isOpen_integralSubgroup.mem_nhds (Subgroup.one_mem _)
  have h2 : ∀ᶠ a : IdeleGroup k K in 𝓝 1, ∀ u ∈ hv.toFinset, ∃ b : IdeleGroup k L,
      IdeleGroup.norm (K := K) b = IdeleGroup.placeIdele u (a u) ∧
      (a ∈ henselianIdeles v → b ∈ henselianIdeles w) :=
    (eventually_all_finset hv.toFinset).mpr fun u hu =>
      eventually_lift_one_place v w hd u (hv.mem_toFinset.mp hu)
  filter_upwards [h1, h2] with a ha he
  choose! b hb using he
  refine ⟨∏ u ∈ hv.toFinset, b u, ?_, fun hh =>
    (henselianIdeles w).prod_mem fun u hu => (hb u hu).2 hh⟩
  rw [map_prod, Finset.prod_congr rfl (fun u hu => (hb u hu).1)]
  symm
  rw [← div_eq_one, ← map_div]
  apply (openCurveIdele v).toMonoidHom.mem_ker.mp
  rw [openCurveIdele_ker]
  exact Subgroup.mem_sup_left (div_prod_placeIdele_mem_interior v _ hv.coe_toFinset ha)

end FunctionField.RayClass
