/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormExistence

/-! # Existence theorem for arithmetic henselian classes

The norm subgroup attached to an actual inverse image of an open in
a number ring is detected on the dense henselian subgroup. This gives
finite index and existence for all open henselian subgroups.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "Ω" => SeparableClosure K

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]

local notation "d" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
local notation "i" => pullback.fst d j
local notation "f" => pullback.snd d j
local notation "h" => Eq.symm (pullback.condition («f» := d) (g := j))
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (push K E j i f h))
local notation "Nₕ" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (henselianNorm K E _ _ (maps_places K E j i f h)))

/-- The inverse image of the complete norm subgroup is the henselian norm
subgroup for the same extension of number fields. -/
theorem comap_inverseImage_norm : (N).comap (H).subtype = Nₕ := by
  let := integral_inverseImage K j E
  exact comap_classNorm_range K E _ _ (maps_places K E j i f h)
    (finite_missing_places K j) (finite_missing_places E i)

theorem open_henselian_finiteIndex (S : Subgroup H) (ho : IsOpen (S : Set H)) :
    S.FiniteIndex := by
  let T : OpenSubgroup H := ⟨S, ho⟩
  let R := (henselianOpenEquiv K U (finite_missing_places K j)).symm T
  have := open_finiteIndex K j R.toSubgroup R.isOpen
  let e := ProCGroups.denseOpenQuotientEquiv (H).subtype continuous_subtypeVal
    (dense_henselianClasses K U (finite_missing_places K j)).denseRange_subtypeVal S R
    (comap_closure_henselian K U T)
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_equiv _ e.toEquiv.symm)

/-- Every open henselian subgroup is the norm group of a connected finite
étale inverse image from a finite abelian extension, and conversely. -/
theorem isOpen_iff_henselianNorm (S : Subgroup H) :
    IsOpen (S : Set H) ↔
    ∃ F : IntermediateField K Ω, ∃ hF : FiniteDimensional K F,
      letI := hF
      letI := NumberField.of_module_finite K F
      let b := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 F)))
      IsAbelianGalois K F ∧ IsIntegral (pullback b j) ∧ IsFiniteEtale (pullback.snd b j) ∧
        (henselianNorm K F _ _ (maps_places K F j (pullback.fst b j)
          (pullback.snd b j) pullback.condition.symm)).toMonoidHom.range = S := by
  constructor
  · intro ho
    let T : OpenSubgroup H := ⟨S, ho⟩
    have ht := isOpen_closure_henselian K U (finite_missing_places K j) T
    obtain ⟨F, hF, ha, hi, he, hn⟩ := (isOpen_iff_norm K j _).mp ht
    let := NumberField.of_module_finite K F
    refine ⟨F, hF, ha, hi, he, ?_⟩
    rw [← comap_inverseImage_norm, hn]
    exact comap_closure_henselian K U T
  · rintro ⟨F, hF, _, _, _, rfl⟩
    let := NumberField.of_module_finite K F
    exact isOpen_henselianNorm_range K F _ _ _ (finite_missing_places K j)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
