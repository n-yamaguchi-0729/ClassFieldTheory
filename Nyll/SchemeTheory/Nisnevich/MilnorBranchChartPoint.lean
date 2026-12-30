/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchChart

/-! # Uniqueness and local properties of the branch selected by a chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

variable {A : NormalizedComponent p} {f : Y ⟶ X} {s : A.scheme} {y : Y}

namespace Chart

variable (c : A.Chart f s y) (hc : c.Covers)

include hc in
theorem point_eq (B : NormalizedComponent q) (e : f q = p)
    (t : B.scheme) (ht : B.inclusion t = y) (hs : A.map B f e t = s) :
    q = c.point := by
  obtain ⟨D, j, l, _, _, _, _, _, h₁, h₂⟩ := hc B e t ht hs
  have hj := j.map_genericPoint_of_denseRange (denseRange_of_etale j)
  have hl : l (genericPoint D) = genericPoint c.scheme := by
    apply c.base.eq_genericPoint_of_map_genericPoint
    rw [← Hom.comp_apply, h₂, Hom.comp_apply, hj]
    exact (A.map B f e).map_genericPoint_of_denseRange (A.map_dense B f e)
  have he := congrArg (fun k : D ⟶ Y => k (genericPoint D)) h₁
  change c.ambient (l (genericPoint D)) = B.inclusion (j (genericPoint D)) at he
  rw [hl, hj, B.generic] at he
  exact he.symm

include hc in
theorem eq_and_pointed (B : NormalizedComponent c.point) (t : B.scheme)
    (ht : B.inclusion t = y) (hs : A.map B f c.image t = s) :
    t = B.lift c.ambient rfl c.centre ∧
    (maximalIdeal (A.scheme.presheaf.stalk (A.map B f c.image t))).map
        ((A.map B f c.image).stalkMap t).hom = maximalIdeal (B.scheme.presheaf.stalk t) ∧
      Function.Surjective (ResidueField.map ((A.map B f c.image).stalkMap t).hom) := by
  obtain ⟨D, j, l, a, _, _, ha, hl, h₁, _⟩ := hc B c.image t ht hs
  have : IsNormal D := isNormal_of_etale j
  let v := B.lift c.ambient rfl
  have hj : (j ≫ B.inclusion) (genericPoint D) = c.point := by
    rw [Hom.comp_apply, j.map_genericPoint_of_denseRange (denseRange_of_etale j), B.generic]
  have h : l ≫ v = j := by
    refine (B.existsUnique_lift (j ≫ B.inclusion) hj).unique ?_ rfl
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => l ≫ k) (B.lift_inclusion c.ambient rfl)).trans h₁)
  have hv : v (l a) = t := (congrArg (fun k : D ⟶ B.scheme => k a) h).trans ha
  refine ⟨hv.symm.trans (congrArg v hl), ?_⟩
  have : IsOpenImmersion (l ≫ v) := by rw [h]; infer_instance
  have he : v ≫ A.map B f c.image = c.base := c.lift_map B
  have : Etale (v ≫ A.map B f c.image) := by rw [he]; infer_instance
  have hs' : Function.Surjective ((v ≫ A.map B f c.image).residueFieldMap (l a)).hom := by
    rw [he, hl]
    exact c.residue_surjective
  rw [← hv]
  exact pointed_of_open_retract (A.map B f c.image) v l a hs'

include hc in
theorem pointed (B : NormalizedComponent q) (e : f q = p)
    (t : B.scheme) (ht : B.inclusion t = y) (hs : A.map B f e t = s) :
    (maximalIdeal (A.scheme.presheaf.stalk (A.map B f e t))).map
        ((A.map B f e).stalkMap t).hom = maximalIdeal (B.scheme.presheaf.stalk t) ∧
      Function.Surjective (ResidueField.map ((A.map B f e).stalkMap t).hom) := by
  have h := c.point_eq hc B e t ht hs
  subst q
  exact (c.eq_and_pointed hc B t ht hs).2

include hc in
theorem unique (B : NormalizedComponent q) (e : f q = p)
    {t u : B.scheme} (ht : B.inclusion t = y) (hs : A.map B f e t = s)
    (hu : B.inclusion u = y) (hv : A.map B f e u = s) : t = u := by
  have h := c.point_eq hc B e t ht hs
  subst q
  exact (c.eq_and_pointed hc B t ht hs).1.trans (c.eq_and_pointed hc B u hu hv).1.symm

end Chart

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
