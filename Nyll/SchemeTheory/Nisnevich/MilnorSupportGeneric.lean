/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointBoundary
public import Nyll.SchemeTheory.Nisnevich.VanishingOpen
public import Nyll.SchemeTheory.Nisnevich.SplitEvaluation

/-! # Coniveau at an open generic point

If a dense point is open, its degree-zero local cohomology consists of
the sections on that singleton. On a puncture consisting of the generic
point alone the coniveau and localization boundaries agree.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Abelian Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem forgetSupport_zero_injective (j : V ⟶ U) :
    Function.Injective (forgetSupport G j 0) := by
  intro a b hab
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective a
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective b
  apply congrArg Ext.mk₀
  apply (cancel_epi (quotient X.smallNisnevichTopology j)).mp
  apply (Ext.mk₀_bijective _ _).injective
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  exact hab

variable {x : X} {A : X.Opens}

theorem closureForget_bijective_of_generic (h : ∀ y : X, x ⤳ y)
    (A : X.Opens) (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (closureForget G x A 0) := by
  let i := (inf_le_left : A ⊓ awayPoint x ≤ A)
  refine ⟨forgetSupport_zero_injective (testMap i), fun a => ?_⟩
  apply (res_eq_zero_iff (testMap i) a).mp
  have : IsEmpty (testObj (A ⊓ awayPoint x)).left :=
    ⟨fun z => (mem_awayPoint x z.val).mp z.property.2 (h z.val)⟩
  exact cohomology_empty _

theorem pointClass_bijective_of_singleton (hx : x ∈ A) (ha : ∀ y ∈ A, y = x)
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (pointClass G x hx n) := by
  have hi : ∀ B : X.Opens, x ∈ B → A ≤ B := fun _ hb y hy => (ha y hy).symm ▸ hb
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a he
    obtain ⟨B, hb, h, hz⟩ := (pointClass_eq_zero_iff hx a).mp he
    obtain rfl := le_antisymm h (hi B hb)
    rwa [closureRes_id] at hz
  · intro c
    obtain ⟨B, hb, a, rfl⟩ := exists_pointClass c
    exact ⟨_, pointClass_res hx (hi B hb) a⟩

theorem fromFinite_singleton (z : closedPoints X) {n : ℕ} (a : ClosedPointH G z n) :
    fromFinite G {z} n a = pointIn G z n a := by
  have h : pointSupport G (Finset.mem_singleton_self z) n a = a :=
    relRes_id (le_top : punctured {z} ≤ ⊤) a
  exact (congrArg (fromFinite G {z} n) h.symm).trans (fromFinite_pointSupport _ a)

variable (G) (p : PointOne X) (z : closedPoints X) (h : ∀ y : X, p.val ⤳ y)
    (ha : ∀ y ∈ punctured {z}, y = p.val)

/-- Degree-zero cohomology on an open generic singleton maps isomorphically
to the local cohomology group at that point. -/
def punctureGenericEquiv :
    OpenH G (punctured {z}) 0 ≃+ PointH G p.val 0 :=
  (AddEquiv.ofBijective _ (closureForget_bijective_of_generic h (punctured {z}) G)).symm.trans
    (AddEquiv.ofBijective _ (pointClass_bijective_of_singleton (p.mem_punctured {z}) ha G 0))

theorem pointBoundary_punctureGenericEquiv [NoetherianSpace X]
    (a : OpenH G (punctured {z}) 0) :
    pointBoundary G p 0 (punctureGenericEquiv G p z h ha a) =
      pointIn G z 1 (relBoundary G (le_top : punctured {z} ≤ ⊤) 0 a) := by
  let e := AddEquiv.ofBijective _ (closureForget_bijective_of_generic h (punctured {z}) G)
  change pointBoundary G p 0 (puncturedClass G p {z} 0 (e.symm a)) = _
  rw [pointBoundary_class, show closureForget G p.val (punctured {z}) 0 (e.symm a) = a
    from e.apply_symm_apply a]
  exact fromFinite_singleton z _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
