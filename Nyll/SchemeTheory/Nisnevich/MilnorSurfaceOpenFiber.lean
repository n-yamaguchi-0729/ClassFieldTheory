/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchFiber

/-! # Branches through a point of an open neighbourhood

An open immersion induces a bijection of all branches at the point.
This also identifies the branches over a fixed branch of another
scheme, even if the map out of the ambient scheme is not étale.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor

variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] {y : Y}

theorem map_injective : Function.Injective (map i (y := y)) := by
  intro a b h
  exact Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h))

theorem map_surjective : Function.Surjective (map i (y := y)) := by
  intro p
  obtain ⟨z, hz⟩ := p.property.1.mem_open i.isOpenEmbedding.isOpen_range (Set.mem_range_self y)
  have hs : z ⤳ y := i.isOpenEmbedding.isInducing.specializes_iff.mp (hz.symm ▸ p.property.1)
  have hc : coheight z = 1 :=
    (coheight_eq_of_etale i z).symm.trans ((congrArg coheight hz).trans p.property.2)
  exact ⟨⟨z, hs, hc⟩, Subtype.ext hz⟩

/-- Branches through a point of an open are all the ambient branches through its image. -/
def openEquiv (y : Y) : Branch y ≃ Branch (i y) :=
  Equiv.ofBijective (map i) ⟨map_injective i, map_surjective i⟩

@[simp]
theorem openEquiv_apply (q : Branch y) : openEquiv i y q = q.map i := rfl

variable (g : Z ⟶ X) (f : Y ⟶ X) [Etale f] (e : i ≫ g = f)

include e in
omit [IsOpenImmersion i] in
theorem over_open {p : Branch (f y)} {q : Branch y} (hq : q.map f = p) :
    g (i q.val) = p.val :=
  (congrArg (fun a : Y ⟶ X => a q.val) e).trans (congrArg Subtype.val hq)

/-- The branches of the chart and of the ambient scheme over a chosen branch. -/
def openFiberEquiv (e : i ≫ g = f) (p : Branch (f y)) :
    {q : Branch y // q.map f = p} ≃ {r : Branch (i y) // g r.val = p.val} :=
  (openEquiv i y).subtypeEquiv fun q => by
    change q.map f = p ↔ g (i q.val) = p.val
    rw [← Hom.comp_apply, e]
    exact Subtype.ext_iff

@[simp]
theorem openFiberEquiv_val (p : Branch (f y)) (q : {q : Branch y // q.map f = p}) :
    (openFiberEquiv i g f e p q).val = q.val.map i := rfl

/-- Extension of a branch function over any map with prescribed image of the point. -/
def pullResidue {z : Z} (q : Branch z) {x : X} (h : g q.val = x) :
    K (X.residueField x) 1 →+ K (Z.residueField q.val) 1 := by
  subst x
  exact RingMilnor.map (g.residueFieldMap q.val).hom 1

@[simp]
theorem pullResidue_rfl {z : Z} (q : Branch z) :
    pullResidue g q rfl = RingMilnor.map (g.residueFieldMap q.val).hom 1 := rfl

theorem pullUnit_open {p : Branch (f y)} (q : Branch y) (hq : q.map f = p)
    (a : K (X.residueField p.val) 1) :
    pullUnit f q hq a = pullUnit i q rfl (pullResidue g (q.map i) (over_open i g f e hq) a) := by
  subst p
  subst f
  rw [pullUnit_rfl, pullUnit_rfl, residueFieldMap_comp]
  exact DFunLike.congr_fun (RingMilnor.map_comp (g.residueFieldMap (i q.val)).hom
    (i.residueFieldMap q.val).hom 1) a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
