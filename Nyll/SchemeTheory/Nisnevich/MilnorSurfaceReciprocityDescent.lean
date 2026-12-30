/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncidentPrime
public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExact

/-! # Descent of surface reciprocity through the relative branch relations

Take a normal integral Jacobson surface and a family of characters on
the interior branches of its boundary points. Suppose these characters
satisfy a common modulus and the global sum formula on pairs of functions.
At any regular boundary point, evaluation with values in a group of
bounded exponent kills the relations coming from local Milnor K₂.
In particular the characters descend to the relative branch quotient.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Topology TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hi : genericPoint X ∉ I.support)
    (hdim : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (z : Boundary I)

local notation "R" => X.presheaf.stalk z.val.val
local notation "J" => I.stalkIdeal z.val.val

attribute [local instance] IsNormal.stalk_normal

include hχ hX hd hr hi hdim in
theorem ker_modulusMap_le_ker_localCharacter
    [UniqueFactorizationMonoid (X.presheaf.stalk z.val.val)]
    {m : ℕ} (hm : 0 < m) (ht : ∀ a : A, m • a = 0) :
    (modulusMap (J) 2).ker ≤ (localCharacter (J) (χ z)).ker := by
  have hJ := stalkIdeal_ne_bot_of_generic I hi z.val.val
  let : Finite (boundaryPrimes (J)) := (boundaryPrimes_finite _ hJ).to_subtype
  unfold modulusMap
  rw [boundaryMap_ker_eq_closure _ _ (fun p => branchLocalization_ne_bot _ hJ p.val)]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, v, hu, hv, rfl⟩
  have hu' := incidentPrincipal_of_fraction I z.val.val hd hi hu
  have hv' := incidentRegular_of_fraction I z.val.val hd hi hv
  have h := surfaceCharacter_incident I χ hχ hX hd hr hi (boundaryGenerics_finite I hdim hi)
    z hm ht hu' hv'
  rw [surfaceCharacter_fieldPair, rationalUnitAt_ofRationalUnitAt,
    rationalUnitAt_ofRationalUnitAt] at h
  exact h

include hχ hX hd hr hi hdim in
theorem branchRelations_le_ker_of_exponent
    [UniqueFactorizationMonoid (X.presheaf.stalk z.val.val)]
    {m : ℕ} (hm : 0 < m) (ht : ∀ a : A, m • a = 0) :
    branchRelations (J) ≤ (branchEvaluation (J) (χ z)).ker := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := (mem_branchRelations_iff _ _).mp hb
  exact ker_modulusMap_le_ker_localCharacter I χ hχ hX hd hr hi hdim z hm ht ha

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

include hχ hX hd hr hi hdim in
/-- A finite group of values suffices for reciprocity descent at a regular point. -/
theorem branchRelations_le_ker_of_reciprocity
    [IsRegularLocalRing (X.presheaf.stalk z.val.val)] [Finite A] :
    branchRelations (J) ≤ (branchEvaluation (J) (χ z)).ker :=
  branchRelations_le_ker_of_exponent I χ hχ hX hd hr hi hdim z (m := Nat.card A)
    Nat.card_pos (fun _ => card_nsmul_eq_zero')

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
