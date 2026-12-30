/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExternalRatio
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExternalOpen
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportClosedGerm

/-! # Simultaneous correction at all exterior boundary primes

Approximate the inverse of a given rational function along a finite
family of boundary curves which do not contain the chosen point.
The approximating function belongs to the prescribed principal subgroup
at the chosen point itself.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (I : X.IdealSheafData)

local notation "F" => X.functionField
local notation "g" => X.germToFunctionField U

include hU in
theorem exists_affine_fraction [Nonempty U] (u : X.functionFieldˣ) :
    ∃ a b : Γ(X, U), g a ≠ 0 ∧ g b ≠ 0 ∧ (u : F) * g b = g a := by
  let : IsFractionRing Γ(X, U) (F) := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective Γ(X, U) (u : F)
  have hn : g b ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr (nonZeroDivisors.ne_zero hb)
  have he : (u : F) * g b = g a := (eq_div_iff hn).mp e.symm
  exact ⟨a, b, he ▸ mul_ne_zero u.ne_zero hn, hn, he⟩

theorem germ_ne_zero_of_fraction [Nonempty U] (y : X) (hy : y ∈ U) {a : Γ(X, U)}
    (ha : g a ≠ 0) : X.presheaf.germ U y hy a ≠ 0 := by
  rw [← X.algebraMap_germ_eq_germToFunctionField hy] at ha
  exact fun h => ha (by rw [h, map_zero])

variable (s : Set X) (hs : s.Finite) (hmem : s ⊆ U) (ho : ∀ y ∈ s, ¬ y ⤳ x)
    (hv : ∀ y ∈ s, IsDiscreteValuationRing (X.presheaf.stalk y))
    (hi : genericPoint X ∉ I.support) (hxI : x ∈ I.support) (hsI : s ⊆ I.support)

include hU hx hs hmem ho hv hi hxI hsI in
theorem exists_external_principal_affine (u : X.functionFieldˣ) :
    ∃ l ∈ principalAt I x, ∀ y ∈ s, u * l ∈ principalAt I y := by
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨a, b, ha, hb, e⟩ := exists_affine_fraction hU u
  let f (y : X) (hy : y ∈ U) := X.presheaf.germ U y hy
  let J (y : X) (hy : y ∈ s) := Ideal.span {f y (hmem hy) a * f y (hmem hy) b} * I.stalkIdeal y
  have hJ (y : X) (hy : y ∈ s) : J y hy ≠ ⊥ := by
    apply mul_ne_zero _ (stalkIdeal_ne_bot_of_generic I hi y)
    rw [Ne, show (0 : Ideal (X.presheaf.stalk y)) = ⊥ from rfl, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (germ_ne_zero_of_fraction y (hmem hy) ha)
      (germ_ne_zero_of_fraction y (hmem hy) hb)
  obtain ⟨k, hk, hk'⟩ := exists_section_external_ideals hU x hx s hs hmem ho hv J hJ
  obtain ⟨h, hh, hh'⟩ := exists_section_external_units hU x hx I s hs hmem ho hv
    (fun y _ => stalkIdeal_ne_bot_of_generic I hi y)
  obtain ⟨l, hl, el⟩ := DVR.exists_external_multiplier («F» := (F)) _
    (stalkIdeal_ne_top_of_mem I x hxI) hh hk (f x hx a) (f x hx b)
  have he : (l : F) * g (h * a + k) = g (h * b + k) := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hx,
      ← X.algebraMap_germ_eq_germToFunctionField hx]
    simp only [map_add, map_mul] at el ⊢
    exact el
  refine ⟨l, hl, fun y hy => ?_⟩
  apply DVR.principal_of_external_multiplier _ (stalkIdeal_ne_top_of_mem I y (hsI hy))
    (germ_ne_zero_of_fraction y (hmem hy) ha) ((X.mem_basicOpen _ y (hmem hy)).mp (hh' hy))
    (hk' y hy)
  · rwa [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField]
  · rw [← X.algebraMap_germ_eq_germToFunctionField (hmem hy),
      ← X.algebraMap_germ_eq_germToFunctionField (hmem hy)] at he
    simp only [map_add, map_mul] at he ⊢
    exact he

include hs ho hv hi hxI hsI in
theorem exists_external_principal (hX : HasCommonAffine X) (u : X.functionFieldˣ) :
    ∃ l ∈ principalAt I x, ∀ y ∈ s, u * l ∈ principalAt I y := by
  obtain ⟨V, hV, h⟩ := hX _ (hs.insert x)
  exact exists_external_principal_affine hV x (h (Set.mem_insert x _)) I s hs
    ((Set.subset_insert _ _).trans h) ho hv hi hxI hsI u

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
