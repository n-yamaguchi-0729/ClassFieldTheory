/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportValuePull
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportIntegral
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportAffine

/-! # Section boundaries and the residue criterion at a codimension-one closed point

A section extending across the missing point is integral on a pointed
Nisnevich chart. Conversely, a vanishing tame residue gives a regular
Milnor representative on a Zariski neighbourhood of the point.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {n : ℕ}

local notation "𝓕" => absolute (symbolsFunctor (n + 1)) X

variable (U) [IsIntegral U.left] (x : U.left)
    [IsDiscreteValuationRing (U.left.presheaf.stalk x)]

theorem residue_eq_zero_of_section [IsLocallyNoetherian X] [IsNormal X]
    {A : U.left.Opens} (h : genericPoint U.left ∈ A)
    (s : (𝓕).obj.obj (op U)) :
    stalkResidue x n
      (value U h (n + 1) ((𝓕).obj.map (openInclusion U A).op s)) = 0 := by
  obtain ⟨V, _, f, y, hy, hs, a, ha⟩ := exists_pointed_raw x s
  subst x
  have := etale_left f
  have := dvr_of_etale f.left y
  apply (map_bijective n _ hs).injective
  rw [map_zero, ← stalkResidue_pullback f.left y n]
  exact (congrArg (stalkResidue y n) (value_pull_of_lift f h s a ha)).trans
    (stalkResidue_germ y trivial trivial a)

theorem boundary_zero_of_residue [NoetherianSpace U.left]
    (hx : IsClosed ({x} : Set U.left))
    (s : (𝓕).obj.obj (op (openTest U (awayPoint x))))
    (hs : stalkResidue x n (value U (generic_mem_awayPoint x) (n + 1) s) = 0) :
    supportSectionBoundary (𝓕) (openInclusion U (awayPoint x)) s = 0 := by
  obtain ⟨A, ha, hA, b, hb⟩ := exists_germ_of_stalkResidue_zero x _ hs
  let s' : (𝓕).obj.obj (op (openTest U A)) := milnorTestSection U A (n + 1) b
  have he : value U (generic_mem_awayPoint x) (n + 1) s =
      value U hA (n + 1) s' :=
    hb.symm.trans (value_raw U hA b).symm
  obtain ⟨B, hB, i, j, hij⟩ := (value_eq_iff U _ _ _ _).mp he
  obtain ⟨E, he, hE⟩ := exists_near_puncture x B hB
  let D := E ⊓ A
  have hD : ((awayPoint x : U.left.Opens) : Set U.left)ᶜ ⊆ D := by
    intro z hz
    have hz' : x ⤳ z := not_not.mp (fun h' => hz ((mem_awayPoint x z).mpr h'))
    obtain rfl := Set.mem_singleton_iff.mp (hx.closure_subset hz'.mem_closure)
    exact ⟨he, ha⟩
  let k : D ⊓ awayPoint x ≤ B := (inf_le_inf_right _ (inf_le_left : D ≤ E)).trans hE
  let l := (inf_le_right : D ≤ A)
  let t := (𝓕).obj.map (inside (U := U) l).op s'
  apply boundary_eq_zero_of_nearby hD s t
  have h := congrArg ((𝓕).obj.map (inside (U := U) k).op) hij
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    inside_comp, inside_comp] at h
  unfold t
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inside_comp]
  exact h

theorem boundary_eq_zero_iff_residue [IsLocallyNoetherian X] [IsNormal X]
    [NoetherianSpace U.left] (hx : IsClosed ({x} : Set U.left))
    (s : (𝓕).obj.obj (op (openTest U (awayPoint x)))) :
    supportSectionBoundary (𝓕) (openInclusion U (awayPoint x)) s = 0 ↔
      stalkResidue x n (value U (generic_mem_awayPoint x) (n + 1) s) = 0 := by
  refine ⟨fun h => ?_, boundary_zero_of_residue U x hx s⟩
  obtain ⟨a, rfl⟩ := (supportSectionBoundary_eq_zero_iff _ s).mp h
  exact residue_eq_zero_of_section U x _ a

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
