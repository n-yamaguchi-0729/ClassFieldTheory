/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauMilnor
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauCokernel
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlag

/-! # The punctured germ at a point of codimension two in arbitrary Milnor weight

Passing to the cokernel of the first local coniveau map identifies the
punctured cohomology group with the algebraic Gersten quotient of the stalk.
Regularity at the centre is not needed for this identification.
-/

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

open RingMilnor MilnorSupport RingMilnor.Surface

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]

local notation "R" => X.presheaf.stalk x
local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X

theorem map_range_termBoundary (x : X) (n : ℕ) :
    (termBoundary (M n) x 0 0).range.map (primeEquiv x n).toAddMonoidHom =
      (Gersten.residues (X.presheaf.stalk x) n).range := by
  ext a
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, (primeEquiv_termBoundary b).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨c, rfl⟩ := (Puncture.Weighted.stalkFunctionEquiv x n).surjective b
    obtain ⟨d, rfl⟩ := (fieldEquiv x (n + 2)).surjective c
    exact ⟨_, ⟨d, rfl⟩, primeEquiv_termBoundary d⟩

variable (hd : coheight x = 2)

/-- The algebraic Gersten quotient computes the punctured degree-one group. -/
def surfaceEquiv (n : ℕ) : Germ (M n) x 1 ≃+ Gersten.Classes (R) n :=
  (cokernelEquiv (r := 0) (n := 0) hd le_rfl (M n)).symm.trans
    (QuotientAddGroup.congr _ _ (primeEquiv x n) (map_range_termBoundary x n))

theorem surfaceEquiv_termsToGerm (a : Terms (M n) x 1 1) :
    surfaceEquiv hd n (termsToGerm (r := 1) hd (M n) 1 a) =
      QuotientAddGroup.mk (primeEquiv x n a) := by
  let e := cokernelEquiv (r := 0) (n := 0) hd le_rfl (M n)
  exact congrArg (QuotientAddGroup.congr _ _ (primeEquiv x n) (map_range_termBoundary x n))
    (e.symm_apply_apply (QuotientAddGroup.mk a))

variable [IsRegularLocalRing (X.presheaf.stalk x)]

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

/-- A parameter flag gives generators of the punctured cohomology group. -/
def flagGerm (a : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    K (X.residueField x) n →+ Germ (M n) x 1 :=
  (surfaceEquiv hd n).symm.toAddMonoidHom.comp (Gersten.flagClass a n)

theorem surfaceEquiv_flagGerm (a : ParameterFlag (X.presheaf.stalk x))
    (b : K (X.residueField x) n) :
    surfaceEquiv hd n (flagGerm hd a n b) = Gersten.flagClass a n b :=
  (surfaceEquiv hd n).apply_symm_apply _

theorem flagGerm_surjective (a : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    Function.Surjective (flagGerm hd a n) := by
  have h : ringKrullDim (R) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hd]
    norm_num
  exact (surfaceEquiv hd n).symm.surjective.comp (Gersten.flagClass_surjective a n h)

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
