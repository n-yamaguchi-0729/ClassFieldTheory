/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedCohomology
public import Nyll.SchemeTheory.Nisnevich.SliceSupported

/-! # Comparing coefficients on a punctured henselian scheme

An identification on the open complement suffices in local degrees
at least two. This variant of the localization isomorphism records
its functoriality for a change of coefficients in both sites. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens} (x : closedPoints X)
    (h : U = punctured {x}) {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ X) {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {A B : Sheaf U.toScheme.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (i : (openRestriction U).obj F ≅ A) (j : (openRestriction U).obj G ≅ B) {n : ℕ}

include h e in
/-- Localization followed by an identification on the open complement. -/
def puncturedCoefficientEquiv (n : ℕ) :
    PointH F x.val (n + 2) ≃+ Sheaf.H.{u + 1} A (n + 1) :=
  (henselianPunctureEquiv x h e F n).symm.trans
    (AddEquiv.ofBijective (Sheaf.H.map i.hom (n + 1)) (coeff_bijective _ i.hom (n + 1)))

theorem puncturedCoefficientEquiv_apply (a : PointH F x.val (n + 2)) :
    puncturedCoefficientEquiv x h e i n a =
      Sheaf.H.map i.hom (n + 1) ((henselianPunctureEquiv x h e F n).symm a) := rfl

theorem puncturedCoefficientEquiv_natural (t : F ⟶ G) (s : A ⟶ B)
    (he : (openRestriction U).map t ≫ j.hom = i.hom ≫ s) (a : PointH F x.val (n + 2)) :
    puncturedCoefficientEquiv x h e j n (pointMap t x.val (n + 2) a) =
      Sheaf.H.map s (n + 1) (puncturedCoefficientEquiv x h e i n a) := by
  obtain ⟨b, rfl⟩ := (henselianPunctureEquiv x h e F n).surjective a
  rw [henselianPunctureEquiv_natural, puncturedCoefficientEquiv_apply,
    puncturedCoefficientEquiv_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, he]

end AlgebraicGeometry.Scheme.Nisnevich
