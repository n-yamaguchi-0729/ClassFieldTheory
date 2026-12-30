/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalMoving
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
import Nyll.EtaleFundamentalGroups.Frobenius.Density

/-! # Density of arithmetic reciprocity by Hilbert specialization -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p] [QuasiCompact p]
    [IsSeparated p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "Ab" => TopologicalAbelianization.mk
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

/-- Every finite abelian quotient is realized on a single horizontal curve. -/
theorem dense_reciprocity : DenseRange ρ := by
  intro b
  obtain ⟨g, hg⟩ := TopologicalAbelianization.surjective_mk _ b.toMul
  rw [mem_closure_iff]
  intro V hV hb
  let U := (fun a ↦ Additive.ofMul (Ab _ (g * a))) ⁻¹' V
  have hu : IsOpen U := hV.preimage (continuous_ofMul.comp
    (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id)))
  have h1 : 1 ∈ U := by
    change Additive.ofMul (Ab _ (g * 1)) ∈ V
    rw [mul_one, hg]
    exact hb
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hu h1
  obtain ⟨C, -, hn, hi⟩ := exists_inert_horizontal p (quotientProj N)
    (quotientProj_surjective N) ⊤ ⟨⟨genericPoint X, trivial⟩⟩
  obtain ⟨K, _, _, j, _⟩ := C.base.exists_horizontal_open C.dimension_normalized.le hn
  let w := C.normalized.algClosedPointHom (genericPoint _)
  obtain ⟨s⟩ := nonempty_fiber_iso (w ≫ C.inclusion) z
  obtain ⟨c, hc⟩ := hi w s (quotientProj N g)
  let d := s.conjAut (fundamentalGroupHom C.inclusion w c)
  have hh : g⁻¹ * d ∈ N.toSubgroup := quotientProj_eq_one_iff.mp (by
    rw [map_mul, map_inv, show quotientProj N d = quotientProj N g from hc, inv_mul_cancel])
  have hv : Additive.ofMul (Ab _ (g * (g⁻¹ * d))) ∈ V := hN hh
  rw [mul_inv_cancel_left] at hv
  obtain ⟨a, ha⟩ := (arithmeticSequence_horizontal K j C.base w).surjective
    (Additive.ofMul (Ab _ c))
  refine ⟨_, hv, push C.base p C.inclusion a, Additive.toMul.injective ?_⟩
  rw [← reciprocity_push C.base p C.inclusion w z, ha]
  exact abelianFundamentalGroupHom_mk w _ z s c

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
