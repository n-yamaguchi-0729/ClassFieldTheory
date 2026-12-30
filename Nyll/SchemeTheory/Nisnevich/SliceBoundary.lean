/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SlicePairMap
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary

/-! # Change of étale slice and localization boundaries

The exact adjunction compares Yoneda products with the classes of
the exact sequences of support objects. It therefore also compares
the connecting morphisms with a section as input. -/

@[expose] public section

noncomputable section

universe w₁ w₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{w₁} C] [HasExt.{w₂} D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem extEquiv_boundary (adj : L ⊣ R) {S : ShortComplex C} (hS : S.ShortExact)
    {F : D} {n : ℕ} (a : Ext (L.obj S.X₁) F n) :
    adj.extEquiv (boundary (hS.map_of_exact L) F n a) =
      boundary hS (R.obj F) n (adj.extEquiv a) := by
  have h := adj.extEquiv_naturality_left hS.extClass a (Nat.add_comm 1 n)
  rw [Ext.mapExactFunctor_extClass] at h
  exact h

end CategoryTheory.Sheaf.Support

universe u

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

variable {X : Scheme.{u}} (P : X.Etale) {U V U' V' : P.left.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

local notation "C" => smallEtaleCompose P.hom
local notation "L" => extendFromTest P
local notation "J" => P.left.smallNisnevichTopology
local notation "K" => X.smallNisnevichTopology

/-- Change the ambient site of a support class while keeping the pair of schemes fixed. -/
def sliceSupport (f : V ⟶ U) (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) :
    supported ((C).map f) F n →+ supported f ((restrictSheaf P).obj F) n :=
  (extendFromTestAdj P).extEquiv.toAddMonoidHom.comp (pull (extendTestPairHom P f) F n)

theorem sliceSupport_apply (f : V ⟶ U) (a : supported ((C).map f) F n) :
    sliceSupport P f F n a =
      (extendFromTestAdj P).extEquiv (pull (extendTestPairHom P f) F n a) := rfl

theorem sliceSupport_forget (f : V ⟶ U) (a : supported ((C).map f) F n) :
    sliceCohomologyEquiv P U F n (forgetSupport F ((C).map f) n a) =
      forgetSupport ((restrictSheaf P).obj F) f n (sliceSupport P f F n a) := by
  rw [sliceCohomologyEquiv_apply, sliceSupport_apply, forgetSupport, pull_comp,
    ← extendTestPairHom_quotient, ← pull_comp]
  exact (extendFromTestAdj P).extEquiv_naturality_left₀ _ _

theorem sliceSupport_connecting (f : V ⟶ U) [Mono f] [Mono ((C).map f)]
    (a : cohomology ((C).obj V) F n) :
    sliceSupport P f F (n + 1) (connecting F ((C).map f) n a) =
      connecting ((restrictSheaf P).obj F) f n (sliceCohomologyEquiv P V F n a) := by
  have e := boundary_natural ((pair_shortExact (J) f).map_of_exact (L))
    (pair_shortExact (K) ((C).map f)) (extendPairComplexMap P f) a
  exact (congrArg (extendFromTestAdj P).extEquiv e.symm).trans
    (extEquiv_boundary (extendFromTestAdj P) (pair_shortExact (J) f) _)

theorem sliceSupport_map (f : V ⟶ U) (g : V' ⟶ U')
    (i : V ⟶ V') (j : U ⟶ U') (e : i ≫ g = f ≫ j)
    (e' : (C).map i ≫ (C).map g = (C).map f ≫ (C).map j) (a : supported ((C).map g) F n) :
    sliceSupport P f F n
      (supportMap F ((C).map f) ((C).map g) ((C).map i) ((C).map j) e' n a) =
      supportMap ((restrictSheaf P).obj F) f g i j e n (sliceSupport P g F n a) := by
  rw [sliceSupport_apply, sliceSupport_apply, supportMap, pull_comp,
    ← extendTestPairHom_natural P f g i j e e', ← pull_comp]
  exact (extendFromTestAdj P).extEquiv_naturality_left₀ _ _

end AlgebraicGeometry.Scheme.Nisnevich
