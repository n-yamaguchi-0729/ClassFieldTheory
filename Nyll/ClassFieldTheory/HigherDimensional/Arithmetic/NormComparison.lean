/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormSubgroup
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormReciprocity

/-! # Arithmetic norm quotients on the two sides of reciprocity -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

local notation "U" => places K (Set.range j)
local notation "V" => places L (Set.range i)
local notation "C" => Classes K U
local notation "B" => Classes L V

variable {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Θ" => TopologicalAbelianization π₁ᵉᵗ(y)

local notation "ρ" => curveReciprocity K j z
local notation "πf" => abelianFundamentalGroupHom (X := Y) (Y := X) y f z
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom πf)
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (push K L j i f hf))

theorem isQuotientMap_curveReciprocity : IsQuotientMap ρ :=
  (curveEquiv K j z).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk _)

theorem map_normSubgroup : (N).map (ρ).toMonoidHom = R := by
  ext σ
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, curveReciprocity_push K L j i f hf z y b⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨b, rfl⟩ := curveReciprocity_surjective L i y τ
    exact ⟨_, ⟨b, rfl⟩, (curveReciprocity_push K L j i f hf z y b).symm⟩

/-- Exact norm criterion with no hypothesis of étaleness or normality. -/
theorem comap_normSubgroup : (R).comap (ρ).toMonoidHom = N := by
  rw [← map_normSubgroup K L j i f hf z y]
  apply Subgroup.comap_map_eq_self
  rw [curveReciprocity_ker]
  exact component_le_norm K L U V (maps_places K L j i f hf)

local notation "q" =>
  MonoidHom.comp (QuotientGroup.mk' R) (ContinuousMonoidHom.toMonoidHom ρ)

theorem normComparison_ker : (q).ker = N := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', comap_normSubgroup K L j i f hf]

/-- The map on the original arithmetic class groups identifies the
two norm quotients as topological groups. -/
def normComparison : (C ⧸ N) ≃ₜ* (Π ⧸ R) :=
  ProCGroups.quotientComparison (QuotientGroup.mk' _) q
    (QuotientGroup.isQuotientMap_mk _)
    ((QuotientGroup.isQuotientMap_mk R).comp (isQuotientMap_curveReciprocity K j z))
    ((QuotientGroup.ker_mk' _).trans (normComparison_ker K L j i f hf z y).symm)

@[simp]
theorem normComparison_mk (a : C) :
    normComparison K L j i f hf z y (QuotientGroup.mk a) = QuotientGroup.mk (ρ a) :=
  ProCGroups.quotientComparison_apply (QuotientGroup.mk' _) q
    (QuotientGroup.isQuotientMap_mk _)
    ((QuotientGroup.isQuotientMap_mk R).comp (isQuotientMap_curveReciprocity K j z))
    ((QuotientGroup.ker_mk' _).trans (normComparison_ker K L j i f hf z y).symm) a

@[simp]
theorem normComparison_symm_mk (a : C) :
    (normComparison K L j i f hf z y).symm (QuotientGroup.mk (ρ a)) = QuotientGroup.mk a :=
  (normComparison K L j i f hf z y).symm_apply_eq.mpr (normComparison_mk K L j i f hf z y a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
