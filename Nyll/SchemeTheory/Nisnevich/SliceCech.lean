/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SlicePull
public import Nyll.SchemeTheory.Nisnevich.BinaryCechCoefficients

/-! # Étale pullback of a two-open Čech class

The test scheme can have a smaller cover subordinate to the
inverse image cover. In particular this applies to arbitrary
étale neighbourhoods of a punctured open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} (P : X.Etale) {U V W A B : X.Opens}
    {D E L H K : P.left.Opens} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {n : ℕ}

local notation "R" => Functor.obj (restrictSheaf P) F

theorem testRelativePull_res
    (h : E ≤ D) (k : B ≤ U) (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U)
    (r : L ≤ H) (s : A ≤ V) (p : L ≤ P.hom ⁻¹ᵁ A) (q : H ≤ P.hom ⁻¹ᵁ V)
    (m : L ≤ E) (t : H ≤ D) (l : A ≤ B) (o : V ≤ U) (a : RelH F k n) :
    testRelativePull P r s p q F n (relRes F s k l o n a) =
      relRes (R) r h m t n (testRelativePull P h k i j F n a) := by
  have e : inside (U := P) m ≫ inside h = inside r ≫ inside t := by
    rw [inside_comp, inside_comp]
  have ha := supportMap_comp_of_eq (F := F) (n := n)
    (inside r) (testMap s) (testMap k)
    (toOpen P p) (toOpen P q) (testObj_hom_ext _ _)
    (testMap l) (testMap o) (testObj_hom_ext _ _)
    (toOpen P (m.trans i)) (toOpen P (t.trans j)) (testObj_hom_ext _ _) (testObj_hom_ext _ _) a
  have hb := supportMap_comp_of_eq (F := F) (n := n)
    (inside r) (inside h) (testMap k)
    (inside m) (inside t) e
    (toOpen P i) (toOpen P j) (testObj_hom_ext _ _)
    (toOpen P (m.trans i)) (toOpen P (t.trans j)) (testObj_hom_ext _ _) (testObj_hom_ext _ _) a
  exact (congrArg (sliceRelative P r F n) (ha.trans hb.symm)).trans
    (sliceRelative_res P r h m t e _)

variable (a : A ≤ U) (b : B ≤ U) (w : U ≤ A ⊔ B)
    (d : D ≤ H) (e : E ≤ H) (v : H ≤ D ⊔ E)
    (i : D ≤ P.hom ⁻¹ᵁ A) (j : E ≤ P.hom ⁻¹ᵁ B) (l : H ≤ P.hom ⁻¹ᵁ U)
    (q : D ⊓ E ≤ P.hom ⁻¹ᵁ (A ⊓ B))

include j in
theorem testRelativePull_binaryCechSupport (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    testRelativePull P d a i l F 1 (binaryCechSupport a b w F s) =
      binaryCechSupport d e v (R) (F.obj.map (toOpen P q).op s) := by
  apply (binaryCech_bijective d e v _).injective
  rw [← testRelativePull_res P d a i l inf_le_right inf_le_right q j inf_le_left e
    inf_le_left b, binaryCechSupport_res_right]
  exact (testRelativePull_sectionBoundary P inf_le_right inf_le_right q j s).trans
    (binaryCechSupport_res_right (F := R) d e v (F.obj.map (toOpen P q).op s)).symm

include i j in
theorem testOpenPull_binaryCech (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    testOpenPull P l F 1 (binaryCech a b w F s) =
      binaryCech d e v (R) (F.obj.map (toOpen P q).op s) := by
  exact (testRelativePull_forget P d a i l (binaryCechSupport a b w F s)).trans
    (congrArg (relForget (R) d 1) (testRelativePull_binaryCechSupport P a b w d e v i j l q s))

end AlgebraicGeometry.Scheme.Nisnevich
