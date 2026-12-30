/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormSum
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchFinite

/-! # Étale compatibility of individual characters on normalized branches -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

open DVR

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsFinite f] (w : closedPoints Y) (x : closedPoints X)
    (hw : f w.val = x.val) (he : EtaleAt f w.val) (hi : IsIso (f.residueFieldMap w.val))
    (A : NormalizedComponent p) (B : NormalizedComponent q) [B.scheme.IsSeparated]
    (e : f q = p) (hq : height q = 1)
    (I : X.IdealSheafData) (hp : p ∉ I.support) (hx : x.val ∈ I.support)

local notation "T" => {t : closedPoints B.scheme // f (B.inclusion t.val) = x.val}
local notation "g" => A.map B f e
local notation "d" => A.map_dense B f e

omit [IsLocallyNoetherian X] in
theorem height_generic : height (genericPoint A.scheme) = height p :=
  (height_finite_image A.inclusion (genericPoint A.scheme)).symm.trans (congrArg height A.generic)

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [B.scheme.IsSeparated] [IsFinite f] in
theorem comap_inclusion_map :
    (I.comap A.inclusion).comap (g) = (I.comap f).comap B.inclusion := by
  rw [← IdealSheafData.comap_comp, map_inclusion, IdealSheafData.comap_comp]

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [B.scheme.IsSeparated] in
theorem exists_above_fiber (s : A.Fiber x) (t : B.scheme) (ht : (g) t = s.val.val) :
    ∃ j : (T), j.val.val = t := by
  have h : f (B.inclusion t) = x.val :=
    (A.map_over B f e t).symm.trans ((congrArg A.inclusion ht).trans s.property)
  have : t ∈ closedPoints B.scheme :=
    (A.map B f e).preimage_closedPoints_subset_closedPoints
      (show (g) t ∈ closedPoints A.scheme from ht.symm ▸ s.val.property)
  exact ⟨⟨⟨t, this⟩, h⟩, rfl⟩

include hw in
omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [B.scheme.IsSeparated] [IsFinite f] in
theorem over_image (t : B.Fiber w) : f (B.inclusion t.val.val) = x.val :=
  (congrArg f t.property).trans hw

include he hi hq hp hx in
theorem character_mapFiber {C : Type v} [AddCommGroup C]
    (χ : A.Fiber x → Additive A.scheme.functionFieldˣ →+ C)
    (ψ : (T) → Additive B.scheme.functionFieldˣ →+ C)
    (hχ : ∀ i (a : A.scheme.functionFieldˣ), a ∈ principal A.scheme.functionField
      ((I.comap A.inclusion).stalkIdeal i.val.val) → χ i (ofMul a) = 0)
    (hψ : ∀ j (b : B.scheme.functionFieldˣ), b ∈ principal B.scheme.functionField
      (((I.comap f).comap B.inclusion).stalkIdeal j.val.val) → ψ j (ofMul b) = 0)
    (hsum : ∀ b : B.scheme.functionFieldˣ,
      (∑ᶠ j, ψ j (ofMul b)) = ∑ᶠ i, χ i (ofMul (denseFieldNorm (g) (d) b)))
    (t : B.Fiber w) (a : A.scheme.functionFieldˣ) :
    ψ ⟨t.val, over_image f w x hw B t⟩
        (ofMul (Units.map ((g).denseFieldMap (d)).toMonoidHom a)) =
      χ (mapFiber f w x hw A B e t) (ofMul a) := by
  have hA : height (genericPoint A.scheme) = 1 :=
    A.height_generic.trans ((congrArg height e.symm).trans ((height_finite_image f q).trans hq))
  have hB := B.height_generic.trans hq
  have hI : genericPoint A.scheme ∉ (I.comap A.inclusion).support := by
    rw [IdealSheafData.support_comap]
    change A.inclusion (genericPoint A.scheme) ∉ I.support
    rwa [A.generic]
  let s := mapFiber f w x hw A B e t
  have hs : s.val.val ∈ (I.comap A.inclusion).support := by
    rw [IdealSheafData.support_comap]
    change A.inclusion s.val.val ∈ I.support
    rwa [s.property]
  have ht := pointed_mapFiber f w x hw he hi A B e t
  have : Finite (T) := finite_normalization_branches (B.inclusion ≫ f) x
  rw [← comap_inclusion_map f A B e I] at hψ
  exact character_of_norm_sum hA hB (g) (d) (I.comap A.inclusion) hI
    (fun i : A.Fiber x => i.val) Subtype.val_injective (fun j : (T) => j.val)
    Subtype.val_injective (exists_above_fiber f x A B e) χ ψ hχ hψ hsum
    s ⟨t.val, over_image f w x hw B t⟩ hs rfl ht.1 ht.2 a

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
