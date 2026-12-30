/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorExcision

/-! # Section representatives on a pointed étale neighbourhood

A local class in degree one becomes a boundary on a suitable integral
chart. Its boundary representative can be restricted to any smaller
chart of the same point, over a possibly smaller ambient open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

variable {P : X.Etale} {y : P.left} {n : ℕ}

theorem exists_divisor_boundary [IsLocallyNoetherian X] [IsNormal X]
    (h : x ∈ U) (a : ClosureH F x U 1) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (g : P ⟶ testObj U) (y : P.left) (c : PointExcision (schemeMap P) x y)
      (s : F.obj.obj (op (openTest P (awayPoint y)))),
      onClosure F c g 1 a = supportSectionBoundary F (openInclusion P (awayPoint y)) s := by
  obtain ⟨P, hP, hn, g, y, c, he⟩ := exists_pointExcision (n := 0) h (closureForget F x U 1 a)
  let f := openInclusion P (awayPoint y)
  have hz : forgetSupport F f 1 (onClosure F c g 1 a) = 0 :=
    (forgetSupport_map f (testMap (inf_le_left : U ⊓ awayPoint x ≤ U)) (toOpen P (c.outside g))
      g (testObj_hom_ext _ _) a).trans he
  obtain ⟨b, hb⟩ := (forgetSupport_eq_zero_iff f (n := 0) _).mp hz
  let e := cohomologyZeroEquiv (openTest P (awayPoint y)) F
  exact ⟨P, hP, hn, g, y, c, e b, hb.symm.trans
    (congrArg (connecting F f 0) (e.symm_apply_apply b).symm)⟩

variable {Q : X.Etale} {z : Q.left}

theorem PointExcision.onOpens (c : PointExcision (schemeMap P) x y)
    (b : PointExcision (schemeMap Q) x z) (f : Q ⟶ P) :
    awayPoint z ≤ f.left ⁻¹ᵁ awayPoint y := by
  intro t ht
  rw [← c.preimage]
  have he : schemeMap P (f.left t) = schemeMap Q t :=
    congrArg (fun l : Q.left ⟶ X => l t) (MorphismProperty.Over.w f)
  change schemeMap P (f.left t) ∈ awayPoint x
  rw [he]
  exact (show t ∈ (schemeMap Q) ⁻¹ᵁ awayPoint x by rw [b.preimage]; exact ht)

theorem onClosure_pull (c : PointExcision (schemeMap P) x y)
    (b : PointExcision (schemeMap Q) x z) (g : P ⟶ testObj U) (k : Q ⟶ testObj V)
    (f : Q ⟶ P) (i : V ≤ U) (a : ClosureH F x U 1)
    (s : F.obj.obj (op (openTest P (awayPoint y))))
    (hs : onClosure F c g 1 a = supportSectionBoundary F (openInclusion P (awayPoint y)) s) :
    onClosure F b k 1 (closureRes F x i 1 a) =
      supportSectionBoundary F (openInclusion Q (awayPoint z))
        (F.obj.map (onOpens f (c.onOpens b f)).op s) := by
  let p := openInclusion Q (awayPoint z)
  let q := openInclusion P (awayPoint y)
  let j := testMap (inf_le_left : U ⊓ awayPoint x ≤ U)
  let l := testMap (inf_le_left : V ⊓ awayPoint x ≤ V)
  let m := onOpens f (c.onOpens b f)
  have e : m ≫ q = p ≫ f := onOpens_inclusion _ _
  have h : supportMap F p q m f e 1 (onClosure F c g 1 a) =
      onClosure F b k 1 (closureRes F x i 1 a) := by
    let u := toOpen P (c.outside g)
    let v := toOpen Q (b.outside k)
    let w := testMap (inf_le_inf_right (awayPoint x) i)
    exact (supportMap_comp_of_eq p q j m f e u g (testObj_hom_ext _ _)
      (v ≫ w) (k ≫ testMap i) (testObj_hom_ext _ _) (testObj_hom_ext _ _) a).trans
        (supportMap_comp_of_eq p l j v k (testObj_hom_ext _ _) w (testMap i)
          (testObj_hom_ext _ _) (v ≫ w) (k ≫ testMap i) (testObj_hom_ext _ _) rfl a).symm
  rw [← h, hs]
  exact (supportSectionBoundary_natural p q m f e s).symm

end AlgebraicGeometry.Scheme.Nisnevich
