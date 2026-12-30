/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SlicePair
public import Nyll.SchemeTheory.Nisnevich.SliceCohomology

/-! # Locality of the coefficient sheaf for cohomology with supports

By the exact slice adjunction, the relative group of a pair over `P`
only uses the restriction of the coefficients to `P`. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support

namespace CategoryTheory.Sheaf.Support

theorem coeff_bijective {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (A : D) {F G : D} (t : F ⟶ G) [IsIso t] (n : ℕ) :
    Function.Bijective (coeff A t n) := by
  refine ⟨Function.LeftInverse.injective (g := coeff A (inv t) n) ?_,
    Function.RightInverse.surjective (g := coeff A (inv t) n) ?_⟩
  · intro x
    rw [← coeff_comp, IsIso.hom_inv_id, coeff_id]
  · intro x
    rw [← coeff_comp, IsIso.inv_hom_id, coeff_id]

end CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open Stacks.EtaleCohomology (overSmallEtaleEquivalence)

variable {X : Scheme.{u}} (P : X.Etale) {A B : Over P} (g : A ⟶ B)
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

local notation "E" => overSmallEtaleEquivalence P

/-- Comparison of a pair over an étale test object with the same pair on its site. -/
def sliceSupportedEquiv
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    supported g.left F n ≃+ supported ((E).functor.map g) ((restrictSheaf P).obj F) n :=
  (AddEquiv.ofBijective _ (pull_bijective (extendFromTestPairIso P g).hom F n)).trans
    (extendFromTestAdj P).extEquiv

theorem sliceSupportedEquiv_apply (a : supported g.left F n) :
    sliceSupportedEquiv P g F n a =
      (extendFromTestAdj P).extEquiv (pull (extendFromTestPairIso P g).hom F n a) := rfl

theorem sliceSupportedEquiv_natural (t : F ⟶ G) (a : supported g.left F n) :
    sliceSupportedEquiv P g G n (coeff _ t n a) =
      coeff _ ((restrictSheaf P).map t) n (sliceSupportedEquiv P g F n a) := by
  rw [sliceSupportedEquiv_apply, sliceSupportedEquiv_apply, ← coeff_pull]
  exact (extendFromTestAdj P).extEquiv_naturality_right₀ _ t

theorem supported_bijective_of_isIso_restrict (t : F ⟶ G) [IsIso ((restrictSheaf P).map t)]
    {V U : X.Etale} (f : V ⟶ U) (q : U ⟶ P) (n : ℕ) :
    Function.Bijective (coeff (pair X.smallNisnevichTopology f) t n) := by
  let g : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk f rfl
  have h := coeff_bijective (pair P.left.smallNisnevichTopology ((E).functor.map g))
    ((restrictSheaf P).map t) n
  constructor
  · intro a b hab
    apply (sliceSupportedEquiv P g F n).injective
    apply h.injective
    rw [← sliceSupportedEquiv_natural, ← sliceSupportedEquiv_natural]
    exact congrArg (sliceSupportedEquiv P g G n) hab
  · intro b
    obtain ⟨c, hc⟩ := h.surjective (sliceSupportedEquiv P g G n b)
    obtain ⟨a, rfl⟩ := (sliceSupportedEquiv P g F n).surjective c
    exact ⟨a, (sliceSupportedEquiv P g G n).injective
      ((sliceSupportedEquiv_natural P g t a).trans hc)⟩

end AlgebraicGeometry.Scheme.Nisnevich
