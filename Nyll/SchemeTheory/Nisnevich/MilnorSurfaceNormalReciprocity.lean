/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperPair
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperReduction

/-! # Reciprocity descent at a normal surface point

The character of the interior branches kills all relative Milnor
relations. Proper intersection and approximation at the finitely many
common prime components remove the need for a factorial local ring.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hi : genericPoint X ∉ I.support)
    (hdim : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (z : Boundary I)

local notation "J" => I.stalkIdeal z.val.val

attribute [local instance] IsNormal.stalk_normal

include hχ hX hd hr hi hdim

theorem ker_modulusMap_le_ker_localCharacter_of_normal
    {m : ℕ} (hm : 0 < m) (ht : ∀ a : A, m • a = 0) :
    (modulusMap (J) 2).ker ≤ (localCharacter (J) (χ z)).ker :=
  ker_modulusMap_le_ker_of_proper_pairs _ (stalkIdeal_ne_bot_of_generic I hi _) _ hm ht
    (fun _ _ => localCharacter_proper_pair I χ hχ hX hd hr hi
      (boundaryGenerics_finite I hdim hi) z)

theorem branchRelations_le_ker_of_normal_exponent
    {m : ℕ} (hm : 0 < m) (ht : ∀ a : A, m • a = 0) :
    branchRelations (J) ≤ (branchEvaluation (J) (χ z)).ker := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := (mem_branchRelations_iff _ _).mp hb
  exact ker_modulusMap_le_ker_localCharacter_of_normal I χ hχ hX hd hr hi hdim z hm ht ha

/-- Reciprocity descends at every boundary point of a normal surface. -/
theorem branchRelations_le_ker_of_normal_reciprocity [Finite A] :
    branchRelations (J) ≤ (branchEvaluation (J) (χ z)).ker :=
  branchRelations_le_ker_of_normal_exponent I χ hχ hX hd hr hi hdim z (m := Nat.card A)
    Nat.card_pos (fun _ => card_nsmul_eq_zero')

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
