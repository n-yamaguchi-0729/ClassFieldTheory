/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BranchSymbolNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBranchFunction
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchFiberEquiv
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples

/-! # The sum of branch symbols in a pointed étale neighbourhood -/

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

variable [IsIntegral X] (hd : topologicalKrullDim X = 2) (I : Modulus U)
    [IsIntegral Y]

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (g : Y ⟶ X) [IsFinite g]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (g ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)

variable (w : closedPoints Y) (x : closedPoints X) (e : g w.val = x.val)
    (he : EtaleAt g w.val) (hi : IsIso (g.residueFieldMap w.val)) (hx : x.val ∉ U)

local notation "L" => pullModulus g I
local notation "P" => modulusPush q p g qY pY I

local notation "H" => coheight_closedPoint q hd
local notation "G" => coheight_closedPoint qY hdY
omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y] [IsFinite g] in
include e hx in
theorem outside_marked : w.val ∉ g ⁻¹ᵁ U := show g w.val ∉ U from e.symm ▸ hx

local notation "hw" => outside_marked g w x e hx

variable (r : Branch x.val) (hr : r.val ∈ U)

local notation "d" => (Subtype.mk r.val (height_of_branch (H) r) : PointOne X)
local notation "Q" => {t : Branch w.val // g t.val = r.val}

include he hi in
theorem branchSymbol_push_eq_normalized (t : Branch w.val) (ht : t.val ∈ g ⁻¹ᵁ U)
    (h : g t.val = r.val) (A : NormalizedComponent r.val) (B : NormalizedComponent t.val)
    (a : K (X.residueField r.val) 1) :
    (P) (branchSymbol qY pY hdY (L) w (hw) t ht (Branch.pullResidue g t h a)) =
      ∑ᶠ u : B.Fiber w, curveBranchSymbol q p (d) hr I A.projection A.birational
        (NormalizedComponent.mapFiber g w x e A B h u).val
        (curveBranchAbove_outside (d) A.projection x hx
          (NormalizedComponent.mapFiber g w x e A B h u))
        (normalizedCurveFunction (d) A.projection A.birational a) := by
  let c : PointOne Y := ⟨t.val, height_of_branch (G) t⟩
  let b := normalizedCurveFunction (d) A.projection A.birational a
  let b' := normalizedCurveFunction c B.projection B.birational (Branch.pullResidue g t h a)
  have hb : b' = ofMul (Units.map ((A.map B g h).denseFieldMap
      (A.map_dense B g h)).toMonoidHom b.toMul) :=
    Additive.toMul.injective (normalizedCurveFunction_pullResidue g (H) (G) t r h A B a)
  have hsum := finsum_curveBranchSymbol qY pY c ht t.property.2 (L) B.projection
    B.birational w (hw) t.property.1 (Branch.pullResidue g t h a)
  refine (congrArg (P) hsum.symm).trans ?_
  let ft := Fintype.ofFinite (B.Fiber w)
  let : Fintype (CurveBranchesAbove c B.projection w) := ft
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Eq.trans ?_ (curveBranchSymbol_push_over q p g qY pY I c ht t.property.2 B
    w x e he hi hx (d) h hr r.property.2 r.property.1 A u b.toMul)
  exact congrArg (fun z => (P) (curveBranchSymbol qY pY c ht (L) B.projection B.birational u.val
    (curveBranchAbove_outside c B.projection w (hw) u) z)) hb

include he hi in
/-- At an étale point with unchanged residue field the pushforward of
the sum over all upper branches through that point recovers the original
lower branch symbol. No regularity of either prime divisor is required. -/
theorem finsum_branchSymbol_push (h : ∀ t : (Q), t.val.val ∈ g ⁻¹ᵁ U)
    (a : K (X.residueField r.val) 1) :
    (∑ᶠ t : (Q), (P) (branchSymbol qY pY hdY (L) w (hw) t.val (h t)
      (Branch.pullResidue g t.val t.property a))) =
    branchSymbol q p hd I x hx r hr a := by
  let A := NormalizedComponent.ofNagata
    (isNagataScheme_of_locallyOfFiniteType_over_uliftInt q) r.val
  let B (t : (Q)) := NormalizedComponent.ofNagata
    (isNagataScheme_of_locallyOfFiniteType_over_uliftInt qY) t.val.val
  let π (s : A.Fiber x) := curveBranchSymbol q p (d) hr I A.projection A.birational s.val
    (curveBranchAbove_outside (d) A.projection x hx s)
    (normalizedCurveFunction (d) A.projection A.birational a)
  refine Eq.trans ?_ ((NormalizedComponent.finsum_mapFiber g w x e he hi r A B π).trans ?_)
  · exact finsum_congr fun t => branchSymbol_push_eq_normalized q p hd I g qY pY hdY
      w x e he hi hx r hr t.val (h t) t.property A (B t) a
  · exact finsum_curveBranchSymbol q p (d) hr r.property.2 I A.projection A.birational x hx
      r.property.1 a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
