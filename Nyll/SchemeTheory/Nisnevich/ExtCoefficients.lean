/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportSequence

/-! # Change of coefficients for Ext with supports

Restrictions and connecting morphisms are both left Yoneda products.
Their naturality in the coefficient object is associativity of that product. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

section

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    {A B F G L : D} {S : ShortComplex D} {n : ℕ}

/-- Change the coefficient object by postcomposition. -/
abbrev coeff (A : D) (t : F ⟶ G) (n : ℕ) : Ext A F n →+ Ext A G n :=
  (Ext.mk₀ t).postcomp A (add_zero n)

theorem coeff_id (a : Ext A F n) : coeff A (𝟙 F) n a = a :=
  Ext.comp_mk₀_id a

theorem coeff_comp (t : F ⟶ G) (s : G ⟶ L) (a : Ext A F n) :
    coeff A (t ≫ s) n a = coeff A s n (coeff A t n a) := by
  change a.comp (Ext.mk₀ (t ≫ s)) (add_zero n) =
    (a.comp (Ext.mk₀ t) (add_zero n)).comp (Ext.mk₀ s) (add_zero n)
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

theorem coeff_pull (f : A ⟶ B) (t : F ⟶ G) (a : Ext B F n) :
    coeff A t n (pull f F n a) = pull f G n (coeff B t n a) :=
  Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ f) a (Ext.mk₀ t) (zero_add n)

theorem coeff_boundary (hS : S.ShortExact) (t : F ⟶ G) (a : Ext S.X₁ F n) :
    coeff S.X₃ t (n + 1) (boundary hS F n a) =
      boundary hS G n (coeff S.X₁ t n a) :=
  Ext.comp_assoc_of_third_deg_zero hS.extClass a (Ext.mk₀ t) (Nat.add_comm 1 n)

end

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
    {F G : Sheaf J AddCommGrpCat.{u + 1}} {n : ℕ}

theorem coeff_connecting {V U : C} (f : V ⟶ U) [Mono f] (t : F ⟶ G) (a : cohomology V F n) :
    coeff (pair J f) t (n + 1) (connecting F f n a) =
      connecting G f n (coeff ((free J).obj V) t n a) :=
  coeff_boundary (pair_shortExact J f) t a

theorem coeff_globalEquiv_symm {T : C} (hT : IsTerminal T) (t : F ⟶ G) (a : cohomology T F n) :
    Sheaf.H.map t n ((globalEquiv hT F n).symm a) =
      (globalEquiv hT G n).symm (coeff _ t n a) :=
  coeff_pull (terminalIso J hT).inv t a

end CategoryTheory.Sheaf.Support
