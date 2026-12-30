/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedSieve
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionSymbols

/-! # Local representatives of relative Milnor sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {U V : X.Etale} (I : X.IdealSheafData) {d : ℕ}

local notation "𝓕" => absolute (symbolsFunctor d) X
local notation "𝓖" => relative (symbolsFunctor d) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor d) I)

/-- Forgetting the congruence condition on a test object. -/
def forgetCongruence (U : X.Etale) (d : ℕ) :
    (relative (symbolsFunctor d) I).obj.obj (op U) →+
      (absolute (symbolsFunctor d) X).obj.obj (op U) :=
  ((kernel.ι (reduce (symbolsFunctor d) I)).hom.app (op U)).hom

theorem forgetCongruence_injective (U : X.Etale) (d : ℕ) :
    Function.Injective (forgetCongruence I U d) :=
  (AddCommGrpCat.mono_iff_injective ((kernel.ι (reduce (symbolsFunctor d) I)).hom.app
    (op U))).mp inferInstance

theorem forgetCongruence_res (f : V ⟶ U) (s : (𝓖).obj.obj (op U)) :
    forgetCongruence I V d ((𝓖).obj.map f.op s) =
      (𝓕).obj.map f.op (forgetCongruence I U d s) :=
  ConcreteCategory.congr_hom ((ι).hom.naturality f.op) s

theorem forgetCongruence_class (hd : 0 < d) (U : X.Etale)
    (a : K Γ(U.left, ⊤) d) (ha : a ∈ congruence (closedSectionIdeal I U) d) :
    forgetCongruence I U d (milnorCongruenceClass I hd U a ha) = fromGlobal U d a :=
  milnorCongruenceClass_ι I hd U a ha

/-- A relative section comes locally from a sum of congruence symbols,
on an integral chart with unchanged residue field. -/
theorem exists_pointed_congruence_raw [IsLocallyNoetherian X] [IsNormal X] (hd : 0 < d)
    (x : U.left) (s : (𝓖).obj.obj (op U)) :
    ∃ (V : X.Etale) (_ : IsIntegral V.left) (f : V ⟶ U) (y : V.left),
      f.left y = x ∧ Function.Bijective (f.left.residueFieldMap y).hom ∧
      ∃ a : K Γ(V.left, ⊤) d, a ∈ congruence (closedSectionIdeal I V) d ∧
        fromGlobal V d a = (𝓕).obj.map f.op (forgetCongruence I U d s) := by
  let e := (milnorCongruenceIsoRelative I hd).hom.hom
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (e.app (op U))).surjective s
  let q := toSheafify X.smallNisnevichTopology (milnorCongruenceSections I d)
  let A := Presheaf.imageSieve q (U := U) t
  have hA : A ∈ X.smallNisnevichTopology U :=
    Presheaf.imageSieve_mem X.smallNisnevichTopology q (U := op U) t
  obtain ⟨V, hV, f, y, hy, hb, a, ha⟩ := exists_pointed_in_sieve x A hA
  refine ⟨V, hV, f, y, hy, hb, a.val.down, a.property, ?_⟩
  rw [← forgetCongruence_res, ← forgetCongruence_class I hd V a.val.down a.property]
  apply congrArg (forgetCongruence I V d)
  change e.app (op V) (q.app (op V) a) = _
  rw [ha]
  exact (ConcreteCategory.congr_hom (e.naturality f.op) t).trans (congrArg _ ht)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
