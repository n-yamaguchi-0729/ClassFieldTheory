/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedSieve

/-! # Representing a Milnor section on a pointed integral test chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {d : ℕ}

local notation "M" => milnorSections d (underlying X)
local notation "F" => absolute (symbolsFunctor d) X

theorem etale_left (f : V ⟶ U) : Etale f.left := by
  have : Etale (f.left ≫ U.hom) := by
    rw [MorphismProperty.Over.w f]
    infer_instance
  exact Etale.of_comp _ U.hom

/-- Lift near a specified point without changing its residue field. -/
theorem exists_pointed_raw [IsLocallyNoetherian X] [IsNormal X]
    (x : U.left) (s : (F).obj.obj (op U)) :
    ∃ (V : X.Etale) (_ : IsIntegral V.left) (f : V ⟶ U) (y : V.left),
      f.left y = x ∧ Function.Bijective (f.left.residueFieldMap y).hom ∧
      ∃ a : K Γ(V.left, ⊤) d, fromGlobal V d a = (F).obj.map f.op s := by
  let t := toSheafify X.smallNisnevichTopology (M)
  let A := Presheaf.imageSieve t (U := U) s
  have hA : A ∈ X.smallNisnevichTopology U :=
    Presheaf.imageSieve_mem X.smallNisnevichTopology t (U := op U) s
  obtain ⟨V, hI, f, y, hy, hb, b, h⟩ := exists_pointed_in_sieve x A hA
  exact ⟨V, hI, f, y, hy, hb, b.down, h⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
