/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorStalk

/-! # Vanishing of the residue and regular representatives of Milnor classes -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (x : X)
    {A : X.Opens} {d n : ℕ}

theorem germ_comp_stalk (hx : x ∈ A) (h : genericPoint X ∈ A) (a : K Γ(X, A) d) :
    RingMilnor.map (algebraMap (X.presheaf.stalk x) X.functionField) d
        (RingMilnor.map (X.presheaf.germ A x hx).hom d a) =
      RingMilnor.map (X.presheaf.germ A (genericPoint X) h).hom d a := by
  have : Nonempty A := ⟨⟨x, hx⟩⟩
  have e : (algebraMap (X.presheaf.stalk x) X.functionField).comp
      (X.presheaf.germ A x hx).hom = (X.presheaf.germ A (genericPoint X) h).hom :=
    RingHom.ext fun t => X.algebraMap_germ_eq_germToFunctionField hx t
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, e]

variable [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem stalkResidue_germ (hx : x ∈ A) (h : genericPoint X ∈ A) (a : K Γ(X, A) (n + 1)) :
    stalkResidue x n (RingMilnor.map (X.presheaf.germ A (genericPoint X) h).hom (n + 1) a) = 0 :=
  (stalkResidue_eq_zero_iff x n _).mpr ⟨_, germ_comp_stalk x hx h a⟩

theorem exists_germ_of_stalkResidue_zero (a : K X.functionField (n + 1))
    (ha : stalkResidue x n a = 0) :
    ∃ (A : X.Opens) (_ : x ∈ A) (h : genericPoint X ∈ A) (b : K Γ(X, A) (n + 1)),
      RingMilnor.map (X.presheaf.germ A (genericPoint X) h).hom (n + 1) b = a := by
  obtain ⟨c, rfl⟩ := (stalkResidue_eq_zero_iff x n a).mp ha
  obtain ⟨D, hx, b, rfl⟩ := exists_milnorGerm x c
  have h := ((genericPoint_spec X).specializes trivial).mem_open D.isOpen hx
  exact ⟨D, hx, h, b, (germ_comp_stalk x hx h b).symm⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
