/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldConstruction

/-! # Arithmetic existence theorem for connected finite étale models -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open GlobalClassFieldTheory.GlobalClassFields

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Ω" => SeparableClosure K

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]

local notation "d" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
local notation "i" => pullback.fst d j
local notation "f" => pullback.snd d j
local notation "h" => Eq.symm (pullback.condition («f» := d) (g := j))
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (push K E j i f h))

omit [FiniteDimensional K E] [NumberField E] in
theorem integral_inverseImage : IsIntegral (pullback d j) := by
  let : Algebra (𝓞 K) E := E.algebra'
  have : IsScalarTower (𝓞 K) K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (𝓞 K) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 E) E))
  let b := Spec.map (CommRingCat.ofHom (algebraMap K E))
  have ha : a ≫ d = (b ≫ genericSource K j) ≫ j := by
    rw [Category.assoc, genericSource_comp, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      ((IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) E).symm.trans
        (IsScalarTower.algebraMap_eq (𝓞 K) K E)))
  let t := pullback.lift a (b ≫ genericSource K j) ha
  have : Nonempty (pullback d j : Scheme) := ⟨t (IsLocalRing.closedPoint E)⟩
  exact isIntegral_of_isOpenImmersion i

/-- For an abelian extension, the norm of the connected pullback has
the expected full preimage exactly when the model is étale. -/
theorem norm_comap_iff_etale [IsAbelianGalois K E] :
    (N).comap q = (ideleClassNorm K E).range ↔ IsFiniteEtale f := by
  have := IsNormalIntegral.of_isOpenImmersion j
  rw [← (genericKernel_test K j (genericSource K j) (genericSource_comp K j) E).2,
    ← E.restrictNormalHom_ker, unitKernel_le_iff]
  exact classNorm_comap_eq_iff K E U _ (maps_places K E j i f h)

omit [IsIntegral X] [IsOpenImmersion j] in
theorem open_finiteIndex (H : Subgroup C) (ho : IsOpen (H : Set C)) : H.FiniteIndex := by
  have := ideleClassOpenSubgroup_finiteIndex K (H.comap q)
    (ho.preimage (fromIdeleClass K U).continuous)
  have ht : ((H.comap q).map q).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective _ (surjective_fromIdeleClass K U)
  rwa [Subgroup.map_comap_eq_self_of_surjective (surjective_fromIdeleClass K U)] at ht

/-- Open subgroups are exactly norms of the actual connected finite
étale inverse images from finite abelian extensions of the number field. -/
theorem isOpen_iff_norm (H : Subgroup C) :
    IsOpen (H : Set C) ↔
    ∃ F : IntermediateField K Ω, ∃ hF : FiniteDimensional K F,
      letI := hF
      letI := NumberField.of_module_finite K F
      let b := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 F)))
      IsAbelianGalois K F ∧ IsIntegral (pullback b j) ∧ IsFiniteEtale (pullback.snd b j) ∧
        (push K F j (pullback.fst b j) (pullback.snd b j)
          pullback.condition.symm).toMonoidHom.range = H := by
  constructor
  · intro ho
    obtain ⟨F, hF, ha, he⟩ := exists_openSubgroupClassField_original (H.comap q)
      (ho.preimage (fromIdeleClass K U).continuous)
    let := NumberField.of_module_finite K F
    let b := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 F)))
    have hn : (push K F j (pullback.fst b j) (pullback.snd b j)
        pullback.condition.symm).toMonoidHom.range = H := by
      unfold push
      rw [classNorm_range, he, Subgroup.map_comap_eq_self_of_surjective
        (surjective_fromIdeleClass K U)]
    refine ⟨F, hF, ha, integral_inverseImage K j F, ?_, hn⟩
    apply (norm_comap_iff_etale K j F).mp
    rw [hn, he]
  · rintro ⟨F, hF, _, _, _, rfl⟩
    let := NumberField.of_module_finite K F
    exact isOpen_classNorm_range K F _ _ _

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
