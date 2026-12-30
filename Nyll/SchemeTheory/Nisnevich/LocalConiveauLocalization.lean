/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauTerms

/-! # Localization at a generization for the local coniveau complex -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

variable (e : y ⤳ x)

/-- View a generization of `y` as a generization of `x`. -/
def Stratum.extend (p : Stratum y r) : Stratum x r :=
  ⟨p.val, p.property.1.trans e, p.property.2⟩

include e in
theorem Below.localize (h : Below x r U) : Below y r U :=
  fun z hz => h z (hz.trans e)

/-- The same pair of opens, now viewed in the directed system at a generization. -/
def Pair.localize (P : Pair x r) : Pair y r :=
  ⟨P.upper, P.lower, P.cover.localize e, P.small.localize e, P.le⟩

theorem Pair.localize_mono (h : P ≤ Q) : P.localize e ≤ Q.localize e := h

/-- Localization of a cohomology class on a stratum. -/
def localize (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (r n : ℕ) :
    Layer F x r n →+ Layer F y r n :=
  layerLift (fun P => layerClass F (P.localize e) n) (fun _ _ i a =>
    layerClass_res (Pair.localize_mono e i) a)

theorem localize_class (a : PairH F P n) :
    localize e F r n (layerClass F P n a) = layerClass F (P.localize e) n a :=
  layerLift_class _ _ a

theorem localize_differential (a : Layer F x r n) :
    localize e F (r + 1) (n + 1) (differential F x r n a) =
      differential F y r n (localize e F r n a) := by
  obtain ⟨P, b, rfl⟩ := exists_layerClass a
  rw [differential_class, localize_class, localize_class]
  exact (differential_class (P := P.localize e) (F := F) (n := n) b).symm

theorem localize_includePoint_of_specializes (p : Stratum x r) (h : p.val ⤳ y)
    (a : PointH F p.val n) :
    localize e F r n (includePoint p F n a) =
      includePoint ⟨p.val, h, p.property.2⟩ F n a := by
  obtain ⟨U, k, b, rfl⟩ := exists_singleClass p a
  rw [includePoint_class p k]
  refine (localize_class e (P := Pair.single k p) (F := F) (n := n) b).trans ?_
  exact (includePoint_class ⟨p.val, h, p.property.2⟩ (k.localize e) b).symm

variable [NoetherianSpace X]

theorem project_localize (p : Stratum y r) (a : PairH F P n) :
    project p F (P.localize e) n a = project (p.extend e) F P n a := by
  obtain ⟨U, h, i, j⟩ := p.exists_projection (P.small.localize e) (P.cover.localize e)
  exact (project_apply p (P := P.localize e) (F := F) (n := n) h i j a).trans
    (project_apply (p.extend e) h i j a).symm

theorem component_localize (p : Stratum y r) (a : Layer F x r n) :
    component p F n (localize e F r n a) = component (p.extend e) F n a := by
  obtain ⟨P, b, rfl⟩ := exists_layerClass a
  rw [localize_class, component_class]
  exact (component_class p (P := P.localize e) (F := F) (n := n) b).trans
    (project_localize e p b)

theorem localize_includePoint_of_not_specializes (p : Stratum x r) (h : ¬ p.val ⤳ y)
    (a : PointH F p.val n) : localize e F r n (includePoint p F n a) = 0 := by
  apply (layerEquiv F y r n).symm.injective
  rw [map_zero]
  apply DFinsupp.ext
  intro q
  rw [layerEquiv_symm_apply, component_localize, DFinsupp.zero_apply]
  have he : q.extend e ≠ p := by
    rintro rfl
    exact h q.property.1
  exact component_includePoint_other p he a

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
