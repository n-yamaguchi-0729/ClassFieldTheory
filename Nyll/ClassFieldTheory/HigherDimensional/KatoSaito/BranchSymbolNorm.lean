/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceBranchPushSum
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchSymbol
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower

/-! # Pushforward at a single normalized branch of an arithmetic surface

The modulus may omit the chosen closed point. In the approximation step
we use the product with the reduced boundary ideal to keep the modulus
proper at that point. Both original characters vanish on the smaller
groups of principal units.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow Additive
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport Puncture RingMilnor

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (g : Y ⟶ X) [IsFinite g]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (g ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

variable (I : Modulus U) (c : PointOne Y) (hu : g c.val ∈ U)
    (hc : coheight c.val = 1) (hd : coheight (g c.val) = 1)
    (A : NormalizedComponent (g c.val)) (B : NormalizedComponent c.val)

variable (w : closedPoints Y) (x : closedPoints X) (e : g w.val = x.val)
    (he : EtaleAt g w.val) (hi : IsIso (g.residueFieldMap w.val)) (hx : x.val ∉ U)

local notation "L" => pullModulus g I
local notation "P" => modulusPush q p g qY pY I

local notation "d" => curveImagePoint g c
local notation "M" => modulusSystem q p
local notation "J" => joint U I (boundaryPower U 0)
local notation "m" => A.map B g rfl
local notation "s" t:max => NormalizedComponent.mapFiber g w x e A B rfl t

include hc hd he hi in
theorem curveBranchSymbol_push_of_etaleAt (hs : g c.val ⤳ x.val)
    (t : B.Fiber w) (a : A.scheme.functionFieldˣ) :
    (P) (curveBranchSymbol qY pY c hu (L) B.projection B.birational t.val
      (curveBranchAbove_outside c B.projection w (show w.val ∉ g ⁻¹ᵁ U from
        show g w.val ∉ U from e.symm ▸ hx) t)
      (ofMul (Units.map ((m).denseFieldMap (A.map_dense B g rfl)).toMonoidHom a))) =
    curveBranchSymbol q p (d) hu I A.projection A.birational (s t).val
      (curveBranchAbove_outside (d) A.projection x hx (s t)) (ofMul a) := by
  let χ (i : A.Fiber x) : Additive A.scheme.functionFieldˣ →+ (M).X (OrderDual.toDual I) :=
    curveBranchSymbol q p (d) hu I A.projection A.birational i.val
      (curveBranchAbove_outside (d) A.projection x hx i)
  let ψ (j : NormalizedFibre g c B x) :
      Additive B.scheme.functionFieldˣ →+ (M).X (OrderDual.toDual I) :=
    (P).comp (curveBranchSymbol qY pY c hu (L) B.projection B.birational j.val
      (normalizedFibre_outside g c B x hx j))
  have : B.scheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (B.inclusion ≫ qY)]; infer_instance⟩
  have hJ : (J).val ≤ I.val := joint_le_left U I _
  have hI : g c.val ∉ (J).val.support := (isModulus_iff U _).mp (J).property _ hu
  have hX : x.val ∈ (J).val.support := Or.inr hx
  refine NormalizedComponent.character_mapFiber g w x e he hi A B rfl c.property
    (J).val hI hX χ ψ ?_ ?_ ?_ t a
  · intro i b hb
    exact curveBranchSymbol_eq_zero q p (d) hu I A.projection A.birational i.val _ _ <|
      DVR.principal_mono _ (Scheme.IdealSheafData.stalkIdeal_mono
        (Scheme.IdealSheafData.comap_mono A.inclusion hJ) i.val.val) hb
  · intro j b hb
    have h := curveBranchSymbol_eq_zero qY pY c hu (L) B.projection B.birational j.val
      (normalizedFibre_outside g c B x hx j) (ofMul b)
      (DVR.principal_mono _ (Scheme.IdealSheafData.stalkIdeal_mono
        (Scheme.IdealSheafData.comap_mono B.inclusion
          (Scheme.IdealSheafData.comap_mono g hJ)) j.val.val) hb)
    exact (congrArg (P) h).trans (map_zero _)
  · exact fun b => finsum_curveBranchSymbol_push q p g qY pY I c hu hc hd A B x hx hs (ofMul b)

include hc he hi in
theorem curveBranchSymbol_push_over (r : PointOne X) (h : g c.val = r.val)
    (hr : r.val ∈ U) (hd' : coheight r.val = 1) (hs : r.val ⤳ x.val)
    (T : NormalizedComponent r.val) (t : B.Fiber w) (a : T.scheme.functionFieldˣ) :
    (P) (curveBranchSymbol qY pY c hu (L) B.projection B.birational t.val
      (curveBranchAbove_outside c B.projection w (show w.val ∉ g ⁻¹ᵁ U from
        show g w.val ∉ U from e.symm ▸ hx) t)
      (ofMul (Units.map ((T.map B g h).denseFieldMap (T.map_dense B g h)).toMonoidHom a))) =
    curveBranchSymbol q p r hr I T.projection T.birational
      (NormalizedComponent.mapFiber g w x e T B h t).val
      (curveBranchAbove_outside r T.projection x hx
        (NormalizedComponent.mapFiber g w x e T B h t)) (ofMul a) := by
  obtain ⟨z, hz⟩ := r
  change g c.val = z at h
  subst z
  exact curveBranchSymbol_push_of_etaleAt q p g qY pY I c hu hc hd' T B
    w x e he hi hx hs t a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
