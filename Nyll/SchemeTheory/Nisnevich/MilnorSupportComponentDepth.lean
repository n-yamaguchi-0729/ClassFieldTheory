/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorDepth

/-! # Uniform depth along the reduced closure of a point

The input is a single rational function on the closure, written as
a degree-one class of the residue field at the generic point. For
each point of intersection with the modulus it suffices to test the
branches of the normalization above that point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor RingMilnor.Surface Puncture

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}} [IsIntegral Y]
    (I : X.IdealSheafData) (p : X) (f : Y ⟶ (integralComponentAt p).subscheme)
    (hb : IsBirational f)

local notation "C" => integralComponentAt p
local notation "j" => IdealSheafData.subschemeι (integralComponentAt p)

/-- The unit on the normalization attached to a degree-one class. -/
def normalizedComponentUnit (b : K (X.residueField p) 1) : Y.functionFieldˣ :=
  Units.map (f.denseFieldMap hb.isDominant.denseRange).toMonoidHom (curveFunction p b).toMul

/-- Congruence on every branch over a given point of the ambient scheme. -/
def componentPrincipal (N : ℕ) (x : X) (b : K (X.residueField p) 1) : Prop :=
  ∀ y : closedPoints Y, (f ≫ (j)) y.val = x →
    normalizedComponentUnit p f hb b ∈ DVR.principal Y.functionField
      (((I.comap (f ≫ (j))).stalkIdeal y.val) ^ N)

theorem componentPrincipal_mono {N M : ℕ} (hle : N ≤ M) {x : X}
    {b : K (X.residueField p) 1} (h : componentPrincipal I p f hb M x b) :
    componentPrincipal I p f hb N x b :=
  fun y hy => DVR.principal_mono _ (Ideal.pow_le_pow_right hle) (h y hy)

theorem componentPrincipal_of_global (N : ℕ) (x : X) (hx : x ∈ I.support)
    (b : K (X.residueField p) 1)
    (h : ∀ y : closedPoints Y, y.val ∈ (I.comap (f ≫ (j))).support →
      normalizedComponentUnit p f hb b ∈ DVR.principal Y.functionField
        (((I.comap (f ≫ (j))) ^ N).stalkIdeal y.val)) :
    componentPrincipal I p f hb N x b := by
  intro y hy
  rw [← IdealSheafData.stalkIdeal_pow]
  apply h y
  rw [IdealSheafData.support_comap]
  exact show (f ≫ (j)) y.val ∈ I.support from hy.symm ▸ hx

variable [IsNoetherian X] [IsNormal Y] [IsFinite f] (hd : height p = 1) (hp : p ∉ I.support)

include hd hp in
theorem exists_component_curve_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ (z : (C).subscheme) (_ : (j) z ∈ closedPoints X)
      (_ : (j) z ∈ I.support) (b : K (X.residueField p) 1),
      componentPrincipal I p f hb N ((j) z) b →
        (curveFunction p b).toMul ∈ DVR.principal (C).subscheme.functionField
          ((I.comap (j)).stalkIdeal z) := by
  have : CompactSpace (C).subscheme := QuasiCompact.compactSpace_of_compactSpace (j)
  have : IsNoetherian (C).subscheme := {}
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hc := (height_genericPoint_integralComponent p).trans hd
  have hi : genericPoint (C).subscheme ∉ (I.comap (j)).support := by
    rw [IdealSheafData.support_comap]
    exact show (j) (genericPoint (C).subscheme) ∉ I.support from
      (show (j) (genericPoint (C).subscheme) = p from
        genericPointOf_integralComponentAt p).symm ▸ hp
  obtain ⟨N, hN, h⟩ := exists_normalization_principal_depth hc f hb _ hi
  refine ⟨N, hN, fun z hz hz' b hcong => h z ?_ ?_ _ (fun y hy => ?_)⟩
  · apply mem_closedPoints_iff.mpr
    have he := (mem_closedPoints_iff.mp hz).preimage (j).continuous
    have e : (j) ⁻¹' {(j) z} = {z} := Set.ext fun _ => (j).isClosedEmbedding.injective.eq_iff
    exact e ▸ he
  · rw [IdealSheafData.support_comap]
    exact hz'
  · rw [← IdealSheafData.comap_comp]
    exact hcong y (congrArg (j) hy)

include hd hp in
theorem exists_component_principal_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : X) (_ : x ∈ closedPoints X) (_ : x ∈ I.support)
      (q : HeightOnePrime (X.presheaf.stalk x)) (e : pointOfHeightOnePrime q = p)
      (b : K (X.residueField p) 1), componentPrincipal I p f hb N x b →
        stalkBranchEquiv x q (e.symm ▸ b) ∈ branchPrincipal (I.stalkIdeal x) q := by
  obtain ⟨N, hN, h⟩ := exists_component_curve_depth I p f hb hd hp
  refine ⟨N, hN, fun x hxc hx q e b ha => ?_⟩
  subst p
  exact (stalkBranchEquiv_mem_branchPrincipal_iff I x q b).mpr
    (h (closurePointOfHeightOnePrime q) hxc hx b ha)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
