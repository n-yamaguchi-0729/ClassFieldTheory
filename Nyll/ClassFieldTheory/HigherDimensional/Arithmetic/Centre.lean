/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModelMap

/-! # Centres of missing finite places over the arithmetic base -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry

variable {R T : Scheme.{u}} [IsIntegral T] (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (g : T ⟶ R)

local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "S" => Spec (CommRingCat.of (𝓞 K))

/-- The map to the base extends across this place. The open neighbourhood
of the place contains the whole original curve. -/
def HasCentre (v : V) : Prop :=
  ∃ (U : (S).Opens) (i : T ⟶ U.toScheme) (b : U.toScheme ⟶ R),
    i ≫ U.ι = j ∧ i ≫ b = g ∧ (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ U

omit [NumberField K] [IsIntegral T] [IsOpenImmersion j] in
theorem hasCentre_terminal (p : T ⟶ Spec (.of (ULift.{u} ℤ))) (v : V) :
    HasCentre K j p v := by
  let U : (S).Opens := ⊤
  let i := IsOpenImmersion.lift U.ι j (by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _)
  exact ⟨U, i, specULiftZIsTerminal.from _, IsOpenImmersion.lift_fac _ _ _,
    specULiftZIsTerminal.hom_ext _ _, Set.mem_univ _⟩

omit [NumberField K] in
/-- The intrinsic extension condition can be read off on any open
model of the base on which the composite extends. -/
theorem hasCentre_iff_model {B : Scheme.{u}} [B.IsSeparated]
    (r : R ⟶ B) [IsOpenImmersion r] (l : S ⟶ B) (hl : j ≫ l = g ≫ r) (v : V) :
    HasCentre K j g v ↔ l (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ Set.range r := by
  constructor
  · rintro ⟨U, i, b, hi, hb, hv⟩
    have : IsDominant j := ⟨j.isOpenMap.isOpen_range.dense (Set.range_nonempty j)⟩
    have : IsDominant (i ≫ U.ι) := by rw [hi]; infer_instance
    have : IsDominant i := IsDominant.of_comp_of_isOpenImmersion _ U.ι
    have h : U.ι ≫ l = b ≫ r := by
      apply ext_of_isDominant i
      rw [← Category.assoc, hi, hl, ← Category.assoc, hb]
    exact ⟨b ⟨_, hv⟩, (congrArg (fun a : U.toScheme ⟶ B => a ⟨_, hv⟩) h).symm⟩
  · intro hv
    let U := l ⁻¹ᵁ r.opensRange
    have hj : Set.range j ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨g x, (congrArg (fun a : T ⟶ B => a x) hl).symm⟩
    let i := IsOpenImmersion.lift U.ι j hj
    let b := IsOpenImmersion.lift r (U.ι ≫ l) (by
      rintro _ ⟨x, rfl⟩
      exact x.property)
    have hi : i ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
    have hb : b ≫ r = U.ι ≫ l := IsOpenImmersion.lift_fac _ _ _
    refine ⟨U, i, b, hi, ?_, hv⟩
    rw [← cancel_mono r, Category.assoc, hb, ← Category.assoc, hi, hl]

/-- Descent of a centre along an arbitrary map of number field models.
No ramification hypothesis is imposed. -/
theorem HasCentre.below {F : Type u} [Field F] [NumberField F]
    (r : R ⟶ Spec (.of (𝓞 F))) [IsOpenImmersion r]
    (L : Type u) [Field L] [NumberField L] [Algebra K L]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ T) (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))
    (w : HeightOneSpectrum (𝓞 L)) (h : HasCentre L i (f ≫ g) w) :
    HasCentre K j g (finitePlaceBelow (K := K) w) := by
  obtain ⟨_, he⟩ := exists_algebra_of_model_map F K r j g
  let d := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))
  let l := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (𝓞 K)))
  have e : i ≫ d ≫ l = (f ≫ g) ≫ r := by
    rw [← Category.assoc, ← hf, Category.assoc, ← he, Category.assoc]
  exact (hasCentre_iff_model K j g r l he.symm _).mpr
    ((hasCentre_iff_model L i (f ≫ g) r (d ≫ l) e w).mp h)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
