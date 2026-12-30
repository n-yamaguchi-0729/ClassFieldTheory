/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormLift
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianDensity

/-! # Comparison of actual norm images on open curves

Lift a sufficiently small correction after approximating the source
idèle. This proves equality with the inverse image of the complete norm
subgroup before passing to any topological closure. -/

public section

open AlgebraicCurve Filter Topology
open scoped AlgebraicCurve.Place WithZero

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L]
    {I J : Type*} (v : I → Place k K) (w : J → Place k L)
    (h : ∀ j, (w j).restrict K ∈ Set.range v)
    [Finite k] [Algebra.EssFiniteType k K] [HasPrincipalDivisors k K]
    [HasPrincipalDivisors k L] (hd : Algebra.trdeg k K = 1)
    (hv : (Set.range v)ᶜ.Finite) [Algebra.IsSeparable K L]

include hv

/-- The full norm subgroup is open for every finite separable extension
when the target has finite boundary. -/
theorem isOpen_openCurveNorm_range :
    IsOpen (Set.range (openCurveNorm v w h hd)) := by
  apply (openCurveNorm v w h hd).range.isOpen_of_mem_nhds
  refine Filter.mem_of_superset ((isOpenMap_openCurveIdele v).image_mem_nhds
    (eventually_lift_openCurveNorm v w hd hv)) ?_
  rintro _ ⟨a, ⟨b, he, _⟩, rfl⟩
  exact ⟨openCurveIdele w b, he⟩

include h hd in
/-- A complete norm class represented by a henselian idèle has a
henselian norm representative. -/
theorem exists_henselian_norm_lift (a : IdeleGroup k L)
    (ha : IdeleGroup.norm (K := K) a ∈ henselianIdeles v) :
    ∃ y : IdeleGroup k L, y ∈ henselianIdeles w ∧
      openCurveIdele v (IdeleGroup.norm (K := K) y) =
        openCurveIdele v (IdeleGroup.norm (K := K) a) := by
  have ht : Tendsto (fun d : IdeleGroup k L => IdeleGroup.norm (K := K) (d / a))
      (𝓝 a) (𝓝 1) := by
    have hc : Continuous (fun d : IdeleGroup k L => IdeleGroup.norm (K := K) (d / a)) :=
      IdeleGroup.continuous_norm.comp (continuous_id.div' continuous_const)
    simpa only [div_self', map_one] using hc.tendsto a
  obtain ⟨b, hb, hh⟩ := mem_closure_iff_nhds.mp (dense_henselianIdeles w a) _
    (ht.eventually (eventually_lift_openCurveNorm v w hd hv))
  obtain ⟨z, hz, hz'⟩ := hb
  have hba : IdeleGroup.norm (K := K) (b / a) ∈ henselianIdeles v := by
    rw [map_div]
    exact (henselianIdeles v).div_mem (norm_mem_henselianIdeles hd v w h hh) ha
  refine ⟨b / z, (henselianIdeles w).div_mem hh (hz' hba), ?_⟩
  change openCurveIdele v (IdeleGroup.norm (K := K) z) =
    openCurveIdele v (IdeleGroup.norm (K := K) (b / a)) at hz
  rw [map_div, map_div, hz, ← map_div, ← map_div, div_div_cancel]

/-- Restriction of the actual norm image to the henselian subgroup.
Neither side uses a closure or a modulus. -/
theorem comap_openCurveNorm_range :
    (openCurveNorm v w h hd).range.comap (henselianOpenCurveClasses v).subtype =
      (henselianNorm v w h hd).toMonoidHom.range := by
  ext a
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := surjective_openCurveIdele w x
    change openCurveIdele v (IdeleGroup.norm (K := K) b) = a.val at hx
    have hb := (openCurveIdele_mem_henselian_iff v _).mp
      (hx ▸ a.property : openCurveIdele v (IdeleGroup.norm (K := K) b) ∈
        henselianOpenCurveClasses v)
    obtain ⟨y, hy, he⟩ := exists_henselian_norm_lift v w h hd hv b hb
    exact ⟨⟨_, (openCurveIdele_mem_henselian_iff w y).mpr hy⟩, Subtype.ext (he.trans hx)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, rfl⟩

/-- Openness on the henselian groups follows by pullback. -/
theorem isOpen_henselianNorm_range :
    IsOpen (Set.range (henselianNorm v w h hd)) := by
  change IsOpen ((henselianNorm v w h hd).toMonoidHom.range : Set (henselianOpenCurveClasses v))
  rw [← comap_openCurveNorm_range v w h hd hv]
  exact (isOpen_openCurveNorm_range v w h hd hv).preimage continuous_subtypeVal

end FunctionField.RayClass
