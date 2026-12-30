/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Centre
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FinitePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormCycles

/-! # The relative principal units of an open number ring -/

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

local notation "U" => places K (Set.range j)

/-- Principal units at exactly the finite places with a centre on the
base. Interior places have zero image. -/
def relativeUnits : Subgroup (Classes K U) :=
  ⨆ (v : V) (_ : HasCentre K j g v), localPrincipal K U v

omit [IsIntegral T] [IsOpenImmersion j] in
theorem relativeUnits_le_iff (H : Subgroup (Classes K U)) :
    relativeUnits K j g ≤ H ↔
      ∀ v : V, HasCentre K j g v → localPrincipal K U v ≤ H := by
  simp only [relativeUnits, iSup_le_iff]

omit [IsIntegral T] [IsOpenImmersion j] in
theorem relativeUnits_terminal (p : T ⟶ Spec (.of (ULift.{u} ℤ))) :
    relativeUnits K j p = wildUnits K U := by
  refine le_antisymm ((relativeUnits_le_iff K j p _).mpr fun v _ => le_iSup _ v) ?_
  exact iSup_le fun v => le_iSup₂_of_le v (hasCentre_terminal K j p v) le_rfl

theorem relativeUnits_le_comap_push {F : Type u} [Field F] [NumberField F]
    (r : R ⟶ Spec (.of (𝓞 F))) [IsOpenImmersion r]
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ T) (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))) :
    relativeUnits L i (f ≫ g) ≤ (relativeUnits K j g).comap (push K L j i f hf).toMonoidHom := by
  apply (relativeUnits_le_iff L i (f ≫ g) _).mpr
  intro w hw
  refine (localPrincipal_le_comap_classNorm K U L _ (maps_places K L j i f hf) w).trans
    (Subgroup.comap_mono ?_)
  exact (relativeUnits_le_iff K j g _).mp le_rfl _
    (HasCentre.below K j g r L i f hf w hw)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
