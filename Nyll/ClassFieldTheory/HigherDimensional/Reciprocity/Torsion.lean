/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Completion
public import Nyll.GaloisCohomology.ProfiniteIntegers.CyclotomicTorsionQuotient

/-! # Torsion of the abelian fundamental group and of the completed Chow group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p]
    {z : Spec (.of Ω) ⟶ X}

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "C" => AbstractProfiniteCompletion (Multiplicative (ChowZero p))
local notation "η" => abstractProfiniteCompletionMapMonoidHom (Multiplicative (ChowZero p))

omit [IsIntegral X] [IsProper p] in
/-- The arithmetic part of a finite-order element is trivial. If the arithmetic
kernel is finite, it is exactly the torsion subgroup. -/
theorem torsion_eq_arithmetic_ker
    (hf : Finite (abelianArithmetic k κ p z).toMonoidHom.ker) :
    CommGroup.torsion G = (abelianArithmetic k κ p z).toMonoidHom.ker := by
  apply Subgroup.ext
  intro g
  rw [CommGroup.mem_torsion, MonoidHom.mem_ker]
  constructor
  · intro hg
    have he : profiniteDegree p z g = 1 :=
      ((profiniteDegree p z).toMonoidHom.isOfFinOrder hg).eq_one'
    have h := (profiniteDegree_eq_intCast p z g 0).mp
      ((congrArg Multiplicative.toAdd he).trans Int.cast_zero.symm)
    exact h.trans (map_one (frobeniusPowers k))
  · intro hg
    let H := (abelianArithmetic k κ p z).toMonoidHom.ker
    exact H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : H))

namespace IsClassFieldTheory

variable (h : IsClassFieldTheory p z)

/-- The degree-zero Chow group is determined by the torsion of the
abelianized fundamental group without a choice of Frobenius lift. -/
def torsionEquiv : Multiplicative (ChowZero.degree p).ker ≃* CommGroup.torsion G :=
  h.degreeZeroEquiv.trans (MulEquiv.subgroupCongr (torsion_eq_arithmetic_ker h.finite_ker).symm)

/-- The isomorphism on torsion sends a cycle to its Artin symbol. -/
theorem torsionEquiv_val (a : (ChowZero.degree p).ker) :
    (h.torsionEquiv (Multiplicative.ofAdd a)).val = (reciprocity p z a.val).toMul := rfl

include h in
/-- Every torsion element of the completion is uniquely represented by
a degree-zero class. In particular completion adds no torsion. -/
theorem existsUnique_degreeZero_of_isOfFinOrder {x : C} (hx : IsOfFinOrder x) :
    ∃! a : (ChowZero.degree p).ker, η (Multiplicative.ofAdd a.val) = x := by
  let y : CommGroup.torsion G := ⟨h.completionEquiv x,
    h.completionEquiv.toMulEquiv.toMonoidHom.isOfFinOrder hx⟩
  obtain ⟨a, ha⟩ := h.torsionEquiv.surjective y
  refine ⟨a.toAdd, h.completionEquiv.injective ?_, ?_⟩
  · rw [h.completionEquiv_apply]
    exact congrArg Subtype.val ha
  · intro b hb
    apply Multiplicative.ofAdd.injective
    apply h.torsionEquiv.injective
    rw [ofAdd_toAdd, ha]
    apply Subtype.ext
    change (reciprocity p z b.val).toMul = h.completionEquiv x
    rw [← h.completionEquiv_apply, hb]

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
