/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenRelations
public import Nyll.SchemeTheory.Divisors.StalkIdealExt

/-! # Comparing principal relations on open curves across normalization -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] open_cycle_jacobson

variable {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (I : X.IdealSheafData)

theorem openCongruences_le_boundaryDiagonal_ker (h : ∀ x : X, x ∈ U → x ∉ I.support) :
    openCongruences U I ≤ (boundaryDiagonal I 0).ker := by
  intro a ha
  exact (mem_boundaryDiagonal_ker_iff I 0 a).mpr fun x =>
    AddSubgroup.mem_iInf.mp ha ⟨x.val, fun hx => h _ hx x.property⟩

omit [IsIntegral X] in
theorem exists_modulus_full_support (h : ∀ x : X, x ∈ U → x ∉ I.support) :
    ∃ M : X.IdealSheafData, M ≤ I ∧ M.support = U.compl := by
  refine ⟨I * IdealSheafData.vanishingIdeal U.compl, ?_, ?_⟩
  · apply IdealSheafData.le_iff_stalkIdeal_le.mpr
    intro x
    rw [IdealSheafData.stalkIdeal_mul]
    exact Ideal.mul_le_left
  rw [IdealSheafData.support_mul]
  apply SetLike.coe_injective
  rw [Closeds.coe_sup, IdealSheafData.coe_support_vanishingIdeal]
  exact Set.union_eq_self_of_subset_left (fun x hx hu => h x hu hx)

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hb : IsBirational f)

local notation "J" => I.comap f

include hdX hdY hb in
theorem openPrincipalRelations_le_push :
    openPrincipalRelations U I ≤
      (openPrincipalRelations (f ⁻¹ᵁ U) (J)).map (ZeroCycle.push (f ∣_ U)) := by
  have hf : DenseRange f := hb.isDominant.denseRange
  rintro _ ⟨a, ha, rfl⟩
  let b := RingMilnor.map (f.denseFieldMap hf) 1 a
  have hm : b ∈ openCongruences (f ⁻¹ᵁ U) (J) := by
    apply AddSubgroup.mem_iInf.mpr
    intro y
    exact map_mem_stalkCongruence I f hf y.val.val a
      (AddSubgroup.mem_iInf.mp ha ⟨f.onClosedPoints y.val, y.property⟩)
  refine ⟨_, ⟨b, hm, rfl⟩, ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← restrictCycle_push]
  exact congrArg (restrictCycle U) (push_milnorOrderCycle f hdX hdY hf hb a)

include hdX hdY hb in
theorem exists_push_openPrincipalRelations_le [IsNormal Y] (hU : genericPoint X ∈ U)
    (h : ∀ x : X, x ∈ U → x ∉ I.support) :
    ∃ M : X.IdealSheafData, M ≤ I ∧ M.support = U.compl ∧
      ∃ N : ℕ, (openPrincipalRelations (f ⁻¹ᵁ U) (M.comap f ^ (N + 1))).map
        (ZeroCycle.push (f ∣_ U)) ≤ openPrincipalRelations U I := by
  have hf : DenseRange f := hb.isDominant.denseRange
  obtain ⟨M, hM, hs⟩ := exists_modulus_full_support U I h
  have hi : genericPoint X ∉ M.support := by rw [hs]; exact fun e => e hU
  obtain ⟨N, hN⟩ := exists_normalization_boundary_depth hdX hdY f hf hb M hi
  have ht : ∀ y : Y, y ∈ (f ⁻¹ᵁ U) → y ∉ (M.comap f ^ (N + 1)).support := by
    rw [IdealSheafData.support_pow_succ, IdealSheafData.support_comap, hs]
    exact fun _ hy hn => hn hy
  refine ⟨M, hM, hs, N, ?_⟩
  rintro _ ⟨_, ⟨b, hb', rfl⟩, rfl⟩
  obtain ⟨a, rfl⟩ := (map_bijective 1 (f.denseFieldMap hf)
    (denseFieldMap_bijective_of_birational f hf hb)).surjective b
  have h₁ := openCongruences_le_boundaryDiagonal_ker _ _ ht hb'
  have h₂ := boundaryDiagonal_ker_le_openCongruences U M (by rw [hs]; exact fun _ h => h) (hN h₁)
  refine ⟨a, openCongruences_mono U I hM h₂, ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← restrictCycle_push,
    push_milnorOrderCycle f hdX hdY hf hb]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
