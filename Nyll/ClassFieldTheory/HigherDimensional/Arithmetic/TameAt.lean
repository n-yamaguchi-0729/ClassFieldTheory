/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.UpperGroups

/-! # Tame stabilizers at a finite place and local principal units -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open ProCGroups.Abelian

local notation "Ω" => SeparableClosure K
local notation "G" => Gal(Ω/K)
local notation "B" => TopologicalAbelianization G
local notation "M" => TopologicalAbelianization.mk G

variable (v : HeightOneSpectrum (𝓞 K))

/-- A point is fixed by wild inertia if its stabilizer contains the
kernel of a finite Galois quotient and the preimages of the positive
upper groups for a chosen prolongation in this quotient. Depths in (0,1] suffice by monotonicity.
For a cover we test every point of its geometric generic fibre. -/
def TameAt (H : Subgroup G) : Prop :=
  ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (_ : IsGalois K E),
    E.fixingSubgroup ≤ H ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      upperImage K v E t ≤ H.map (AlgEquiv.restrictNormalHom E)

theorem TameAt.mono {H J : Subgroup G} (h : TameAt K v H) (hle : H ≤ J) : TameAt K v J := by
  obtain ⟨E, _, _, he, hu⟩ := h
  exact ⟨E, inferInstance, inferInstance, he.trans hle,
    fun t ht ht' => (hu t ht ht').trans (Subgroup.map_mono hle)⟩

variable (A : Subgroup (TopologicalAbelianization Gal(SeparableClosure K/K)))
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E]

local notation "P" => RayClass.localHigherUnitClassSubgroup v 1
local notation "H" => A.comap M

theorem upperImage_le_iff (hE : E.fixingSubgroup ≤ H)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    upperImage K v E t ≤ (H).map (AlgEquiv.restrictNormalHom E) ↔
      P ≤ A.comap (absoluteArtin K).toMonoidHom := by
  let r : G →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  let a : Gal(E/K) →* Group.Abelianization Gal(E/K) := Group.Abelianization.of
  let f := FunctionField.absoluteAbelianizedRestrictionOfEmbedding K E E.val
  let S := (P).map (absoluteArtin K).toMonoidHom
  have hr : r.ker ≤ H := by rwa [show r.ker = E.fixingSubgroup from E.restrictNormalHom_ker]
  have hk : a.ker ≤ (H).map r := by
    rw [Group.Abelianization.ker_of,
      ← map_commutator_of_surjective (show Function.Surjective r from
        AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω)]
    exact Subgroup.map_mono ((Group.Abelianization.commutator_le_ker M).trans
      (A.ker_le_comap M))
  have hs : ((S.comap M).map r).map a = S.map f := by
    have he : a.comp r = f.comp M := MonoidHom.ext fun σ =>
      (abelianRestriction_mk K E σ).symm
    rw [Subgroup.map_map, he]
    erw [← Subgroup.map_map _ f M,
      Subgroup.map_comap_eq_self_of_surjective (TopologicalAbelianization.surjective_mk G)]
  have hi : (upperImage K v E t).map a = ((S.comap M).map r).map a :=
    (upperImage_abelian K v E t ht ht').trans hs.symm
  have ha : ∀ T : Subgroup Gal(E/K), T.map a ≤ ((H).map r).map a ↔ T ≤ (H).map r :=
    fun _ => by rw [Subgroup.map_le_map_iff, sup_eq_left.mpr hk]
  rw [← ha, hi, ha, Subgroup.map_le_map_iff, sup_eq_left.mpr hr,
    Subgroup.comap_le_comap_of_surjective (TopologicalAbelianization.surjective_mk G)]
  exact Subgroup.map_le_iff_le_comap

theorem tameAt_iff_principal (ho : IsOpen (A : Set B)) :
    TameAt K v H ↔ P ≤ A.comap (absoluteArtin K).toMonoidHom := by
  constructor
  · rintro ⟨F, _, _, hF, ht⟩
    exact (upperImage_le_iff K v A F hF 1 zero_lt_one le_rfl).mp (ht 1 zero_lt_one le_rfl)
  · intro h
    have hH : IsOpen ((H) : Set G) := ho.preimage (TopologicalAbelianization.mkₜ G).continuous
    let F := IntermediateField.fixedField H
    have he : F.fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, (H).isClosed_of_isOpen hH⟩
    have : FiniteDimensional K F := (InfiniteGalois.isOpen_iff_finite F).mp (he.symm ▸ hH)
    have : IsGalois K F := (InfiniteGalois.normal_iff_isGalois F).mp (by rw [he]; infer_instance)
    exact ⟨F, inferInstance, inferInstance, he.le, fun t ht ht' =>
      (upperImage_le_iff K v A F he.le t ht ht').mpr h⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
