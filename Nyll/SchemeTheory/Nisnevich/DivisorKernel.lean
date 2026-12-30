/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorGenericValue

/-! # The kernel of the codimension-one Milnor boundary

A rational class in the kernel has a Nisnevich section on a Zariski
neighbourhood. Such a section has zero tame residue. Conversely a
class with zero tame residue already comes from the stalk of the
symbol presheaf. -/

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

variable [IsIntegral X] [NoetherianSpace X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]

open RingMilnor

variable {n : ℕ}

local notation "M" n:max => absolute (symbolsFunctor (n + 1)) X

/-- The boundary of a rational Milnor class at a prime divisor. -/
def codimOneMilnor (n : ℕ) : K X.functionField (n + 1) →+ PointH (M n) x 1 :=
  (codimOneBoundary (M n) x).comp (milnorGenericEquiv X (n + 1)).symm.toAddMonoidHom

theorem codimOneMilnor_section (h : x ∈ U)
    (s : (M n).obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneMilnor x n (milnorGenericEquiv X (n + 1)
      (genericSection (M n) _ (punctured_generic_mem h) s)) =
        codimOneSection (M n) x h s := by
  rw [codimOneMilnor, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, codimOneBoundary_section x h]

theorem codimOneMilnor_germ (h : x ∈ U) (a : K Γ(X, U ⊓ awayPoint x) (n + 1)) :
    codimOneMilnor x n (RingMilnor.map (X.presheaf.germ _ (η)
      (punctured_generic_mem h)).hom (n + 1) a) =
        codimOneSection (M n) x h (milnorOpenSection _ (n + 1) a) := by
  rw [← milnorGenericEquiv_section, codimOneMilnor_section x h]

variable [IsLocallyNoetherian X] [IsNormal X]

theorem codimOneMilnor_eq_zero_iff (a : K X.functionField (n + 1)) :
    codimOneMilnor x n a = 0 ↔ stalkResidue x n a = 0 := by
  change codimOneBoundary (M n) x ((milnorGenericEquiv X (n + 1)).symm a) = 0 ↔ _
  rw [codimOneBoundary_eq_zero_iff]
  constructor
  · rintro ⟨U, h, k, s, hs⟩
    rw [← (milnorGenericEquiv X (n + 1)).eq_symm_apply.mp hs]
    exact stalkResidue_of_section h k s
  · intro ha
    obtain ⟨U, h, k, b, rfl⟩ := exists_germ_of_stalkResidue_zero x a ha
    exact ⟨U, h, k, milnorOpenSection U (n + 1) b,
      (milnorGenericEquiv X (n + 1)).eq_symm_apply.mpr (milnorGenericEquiv_section k b)⟩

theorem codimOneMilnor_ker (n : ℕ) :
    (codimOneMilnor x n).ker = (stalkResidue x n).ker :=
  AddSubgroup.ext (codimOneMilnor_eq_zero_iff x)

end AlgebraicGeometry.Scheme.Nisnevich
