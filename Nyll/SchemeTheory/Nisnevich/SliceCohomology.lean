/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceFree
public import Nyll.SchemeTheory.Nisnevich.ExtCoefficients

/-! # Nisnevich cohomology on a localized site

The exact adjunction identifies ambient cohomology on a composite
étale object with cohomology on the localized site. The comparison
commutes both with restriction and with change of coefficients. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} (P : X.Etale) {U V : P.left.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

/-- Computing the ambient group on a test object in the slice. -/
def sliceCohomologyEquiv (U : P.left.Etale)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    cohomology ((smallEtaleCompose P.hom).obj U) F n ≃+
      cohomology U ((restrictSheaf P).obj F) n :=
  (AddEquiv.ofBijective _ (pull_bijective (extendFromTestFreeHom P U) F n)).trans
    (extendFromTestAdj P).extEquiv

theorem sliceCohomologyEquiv_apply
    (a : cohomology ((smallEtaleCompose P.hom).obj U) F n) :
    sliceCohomologyEquiv P U F n a =
      (extendFromTestAdj P).extEquiv (pull (extendFromTestFreeHom P U) F n a) := rfl

theorem sliceCohomologyEquiv_natural (t : F ⟶ G)
    (a : cohomology ((smallEtaleCompose P.hom).obj U) F n) :
    sliceCohomologyEquiv P U G n (coeff _ t n a) =
      coeff _ ((restrictSheaf P).map t) n (sliceCohomologyEquiv P U F n a) := by
  rw [sliceCohomologyEquiv_apply, sliceCohomologyEquiv_apply, ← coeff_pull]
  exact (extendFromTestAdj P).extEquiv_naturality_right₀ _ t

theorem sliceCohomologyEquiv_res (g : V ⟶ U)
    (a : cohomology ((smallEtaleCompose P.hom).obj U) F n) :
    sliceCohomologyEquiv P V F n (res F ((smallEtaleCompose P.hom).map g) n a) =
      res ((restrictSheaf P).obj F) g n (sliceCohomologyEquiv P U F n a) := by
  rw [sliceCohomologyEquiv_apply, sliceCohomologyEquiv_apply, res, pull_comp,
    ← extendFromTestFreeHom_natural, ← pull_comp]
  exact (extendFromTestAdj P).extEquiv_naturality_left₀ _ _

end AlgebraicGeometry.Scheme.Nisnevich
