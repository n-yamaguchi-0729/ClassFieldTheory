/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne

/-! # Detection of Frobenius density by actions on finite étale covers -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {z : Spec (.of Ω) ⟶ X}

/-- A dense set of Frobenius elements realizes every action on a finite fibre. -/
theorem exists_fieldFrobenius_action_of_dense (hd : Dense (fieldFrobeniusElements z))
    (B : FiniteEtale X) (g : π₁ᵉᵗ(z)) :
    ∃ a ∈ fieldFrobeniusElements z, ∀ b : (fiber z).obj B, a • b = g • b := by
  let S (b : (fiber z).obj B) := {a : π₁ᵉᵗ(z) | a • b = g • b}
  have ho (b : (fiber z).obj B) : IsOpen (S b) := by
    have h : Continuous fun a : π₁ᵉᵗ(z) ↦ a • b := continuous_id.smul continuous_const
    exact (isOpen_discrete {g • b}).preimage h
  obtain ⟨a, ha, he⟩ := hd.exists_mem_open (isOpen_iInter_of_finite ho)
    ⟨g, Set.mem_iInter.mpr (fun _ ↦ rfl)⟩
  exact ⟨a, ha, Set.mem_iInter.mp he⟩

/-- On a connected Galois cover it suffices to match the action at one lift.
Deck transformations carry the equality to all other lifts. -/
theorem smul_eq_of_isGalois {B : FiniteEtale X} [IsGalois B] {a g : π₁ᵉᵗ(z)}
    {b : (fiber z).obj B} (he : a • b = g • b) (v : (fiber z).obj B) : a • v = g • v := by
  obtain ⟨d, rfl⟩ := MulAction.exists_smul_eq (Aut B) b v
  exact (ConcreteCategory.congr_hom (a.asIso.hom.naturality d.asIso.hom) b).trans
    ((congrArg ((fiber z).map d.asIso.hom) he).trans
      (ConcreteCategory.congr_hom (g.asIso.hom.naturality d.asIso.hom) b).symm)

omit [IsIntegral X] [IsSepClosed Ω] [IsSepClosed L] in
/-- The action on the fibre is equivariant for transport of the base point. -/
theorem conjAut_smul_fiber {y : Spec (.of L) ⟶ X} (s : fiber z ≅ fiber y)
    (a : π₁ᵉᵗ(z)) {B : FiniteEtale X} (v : (fiber z).obj B) :
    s.conjAut a • (s.hom.app B v) = s.hom.app B (a • v) := by
  have h : a.asIso.hom.app B ≫ s.hom.app B =
      s.hom.app B ≫ (s.conjAut a).asIso.hom.app B := by
    simp only [Iso.conjAut_hom, Iso.conj_apply_asHom, NatTrans.comp_app,
      ← Category.assoc, s.hom_inv_id_app, Category.id_comp]
    rfl
  exact (ConcreteCategory.congr_hom h v).symm

/-- Density survives a map inducing a surjection on fundamental groups. -/
theorem dense_fieldFrobeniusElements_of_surjective (f : Y ⟶ X)
    (y : Spec (.of L) ⟶ Y) (hs : Function.Surjective (fundamentalGroupHom f y))
    (hd : Dense (fieldFrobeniusElements y)) (z : Spec (.of Ω) ⟶ X) :
    Dense (fieldFrobeniusElements z) := by
  let s := (nonempty_fiber_iso (y ≫ f) z).some
  have h := (s.conjAut.surjective.comp hs).denseRange.dense_image
    ((continuous_conjAut s).comp (fundamentalGroupHom f y).continuous) hd
  apply h.mono
  rintro _ ⟨a, ⟨E, _, _, x, ha⟩, rfl⟩
  exact ((ha.map f).conjAut z s).mem

/-- The stabilizers of points of connected Galois covers detect density. -/
theorem dense_fieldFrobeniusElements_of_smul
    (h : ∀ (W : FiniteEtale X) [IsGalois W] (w : (fiber z).obj W) (g : π₁ᵉᵗ(z)),
      ∃ a ∈ fieldFrobeniusElements z, a • w = g • w) :
    Dense (fieldFrobeniusElements z) := by
  intro g
  rw [mem_closure_iff]
  intro V hV hg
  let U := (fun a ↦ g * a) ⁻¹' V
  have hu : IsOpen U := hV.preimage (continuous_const.mul continuous_id)
  have h1 : 1 ∈ U := show g * 1 ∈ V from (mul_one g).symm ▸ hg
  obtain ⟨H, hH⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one hu h1
  obtain ⟨W, _, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber z) H
  obtain ⟨a, ha, he⟩ := h W w g
  have hh : g⁻¹ * a ∈ (H : Subgroup π₁ᵉᵗ(z)) := by
    rw [← hw, MulAction.mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
  have hv : g * (g⁻¹ * a) ∈ V := hH hh
  rw [mul_inv_cancel_left] at hv
  exact ⟨a, hv, ha⟩

end AlgebraicGeometry.FiniteEtale
