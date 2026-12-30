/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalChow
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowReciprocity

/-! # The real-split fundamental group and the forgetful map on ideal classes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale IsDedekindDomain RayClass
open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity

section Full

variable (K : Type u) [Field K] [NumberField K] (U : Set (HeightOneSpectrum (𝓞 K)))
    (hu : U = Set.univ)

local notation "D" => Subgroup.connectedComponentOfOne (Arithmetic.Classes K U)

/-- Transport of narrow reciprocity to the finite places of a proper model. -/
def fullNarrowEquiv : (Arithmetic.Classes K U ⧸ D) ≃* NarrowClassGroup K := by
  subst U
  exact Arithmetic.narrowEquiv K

theorem fullNarrowEquiv_mk (a : IdeleGroup K) :
    fullNarrowEquiv K U hu (QuotientGroup.mk (Arithmetic.fromIdele K U a)) =
      QuotientGroup.mk' (narrowDenominator (K := K)) a := by
  subst U
  exact Arithmetic.narrowEquiv_mk K a

end Full

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "U" => Arithmetic.places K (Set.range j)
local notation "q" => QuotientAddGroup.mk' (realInertia z)
local notation "ρ" => reciprocity p z
local notation "N" => horizontalClassGroupEquiv K j p

/-- Ordinary étale abelianization retains the real signs. -/
def horizontalNarrowEquiv : G ≃* NarrowClassGroup K :=
  (Arithmetic.curveEquiv K j z).symm.toMulEquiv.trans
    (fullNarrowEquiv K U (places_eq_univ_of_proper K j p))

/-- Kato–Saito for a proper horizontal model directly from number field reciprocity. -/
def horizontalChowReciprocity : IntegerChowZero p ≃+ RealSplitAbelian z :=
  AddEquiv.ofBijective (chowReciprocity p z)
    (arithmeticSequence_horizontal K j p z).chowReciprocity_bijective

/-- Ordinary ideal classes correspond to the modified fundamental group. -/
def horizontalRealEquiv : RealSplitAbelian z ≃+ Additive (ClassGroup (𝓞 K)) :=
  (horizontalChowReciprocity K j p z).symm.trans N

theorem horizontalRealEquiv_reciprocity (a : Classes p) :
    horizontalRealEquiv K j p z (q (ρ a)) = N (toChowZero p a) := by
  rw [horizontalRealEquiv, AddEquiv.trans_apply]
  exact congrArg N ((horizontalChowReciprocity K j p z).symm_apply_eq.mpr
    (chowReciprocity_toChowZero p z a).symm)

theorem horizontalNarrowEquiv_idele (a : IdeleGroup K) :
    horizontalNarrowEquiv K j p z
      (ρ (fromNumberIdeleClass K j p (IdeleGroup.toStandardClass K a))).toMul =
      QuotientGroup.mk' (narrowDenominator (K := K)) a := by
  let b := Arithmetic.fromIdele K U a
  have he : (ρ (fromNumberIdeleClass K j p (IdeleGroup.toStandardClass K a))).toMul =
      Arithmetic.curveEquiv K j z (QuotientGroup.mk b) :=
    horizontalEquiv_symm_reciprocity K j p z b
  rw [he]
  let e := fullNarrowEquiv K U (places_eq_univ_of_proper K j p)
  exact (congrArg e ((Arithmetic.curveEquiv K j z).symm_apply_apply
    (QuotientGroup.mk b))).trans (fullNarrowEquiv_mk K U _ a)

/-- The projection to the real-split quotient is precisely the canonical
map forgetting signs, on every element of the absolute abelian group. -/
theorem horizontalRealEquiv_forget (g : G) :
    horizontalRealEquiv K j p z (q (Additive.ofMul g)) =
      Additive.ofMul (narrowToClassGroup (horizontalNarrowEquiv K j p z g)) := by
  obtain ⟨a, ha⟩ := (arithmeticSequence_horizontal K j p z).surjective (Additive.ofMul g)
  obtain ⟨b, rfl⟩ := surjective_fromNumberIdeleClass K j p a
  obtain ⟨x, rfl⟩ := IdeleGroup.toStandardClass_surjective K b
  rw [← ha, horizontalRealEquiv_reciprocity, horizontalClassGroupEquiv_idele,
    ← (show (ρ _).toMul = g from congrArg Additive.toMul ha),
    horizontalNarrowEquiv_idele, narrowToClassGroup_mk]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
