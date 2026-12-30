/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Functoriality of the geometric part of the abelianized fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [ConnectedSpace Y]
    (p : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (q : Y ⟶ Spec (.of k)) (y : Spec (.of L) ⟶ Y)
    (f : X ⟶ Y) (h : f ≫ q = p)

local notation "A" => abelianArithmetic k (AlgebraicClosure k) p x
local notation "B" => abelianArithmetic k (AlgebraicClosure k) q y
local notation "π" => abelianFundamentalGroupHom x f y

include h in
/-- A morphism over the ground field preserves the arithmetic projection,
even for unrelated geometric base points. -/
theorem abelianArithmetic_map (g : TopologicalAbelianization π₁ᵉᵗ(x)) :
    B (π g) = A g := by
  let a := ξ k (AlgebraicClosure k)
  have he := abelianFundamentalGroupHom_comp x f y q a
  rw [h] at he
  exact congrArg (finiteFieldAbelianEquiv k (AlgebraicClosure k)).symm
    (DFunLike.congr_fun he g)

/-- The map on the kernels of the arithmetic projections. These are the
geometric parts of the two arithmetic abelianizations. -/
def abelianGeometricHom : (A).toMonoidHom.ker →ₜ* (B).toMonoidHom.ker := by
  let i := (π).toMonoidHom.comp (A).toMonoidHom.ker.subtype
  have hi (a : (A).toMonoidHom.ker) : i a ∈ (B).toMonoidHom.ker :=
    (abelianArithmetic_map p x q y f h a.val).trans a.property
  have hcont : Continuous i := (π).continuous.comp continuous_subtypeVal
  exact ⟨i.codRestrict _ hi, hcont.subtype_mk hi⟩

/-- On elements this restriction is the ordinary map on abelianizations. -/
theorem abelianGeometricHom_val (a : (A).toMonoidHom.ker) :
    (abelianGeometricHom p x q y f h a).val = π a.val := rfl

/-- The entire kernel of the induced map lies in the geometric part. -/
theorem abelianGeometricHom_injective_iff :
    Function.Injective (abelianGeometricHom p x q y f h) ↔ Function.Injective π := by
  constructor
  · intro hi
    apply (injective_iff_map_eq_one π).mpr
    intro g hg
    have ha : A g = 1 := by
      rw [← abelianArithmetic_map p x q y f h, hg, map_one]
    have he : abelianGeometricHom p x q y f h ⟨g, ha⟩ = 1 := Subtype.ext hg
    exact congrArg Subtype.val (hi (he.trans (map_one _).symm))
  · exact fun hi _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))

/-- If the source is geometrically connected, surjectivity can likewise
be checked on the kernels of the arithmetic projections. -/
theorem abelianGeometricHom_surjective_iff [GeometricallyConnected p] :
    Function.Surjective (abelianGeometricHom p x q y f h) ↔ Function.Surjective π := by
  constructor
  · intro hs g
    obtain ⟨a, ha⟩ := abelianArithmetic_surjective k (AlgebraicClosure k) p x (B g)
    have hb : B (g * (π a)⁻¹) = 1 := by
      rw [map_mul, map_inv, abelianArithmetic_map p x q y f h, ha, mul_inv_cancel]
    obtain ⟨b, he⟩ := hs ⟨g * (π a)⁻¹, hb⟩
    have he' : π b.val = g * (π a)⁻¹ := congrArg Subtype.val he
    refine ⟨b.val * a, ?_⟩
    rw [map_mul, he', inv_mul_cancel_right]
  · intro hs b
    obtain ⟨a, ha⟩ := hs b.val
    have he : A a = 1 := by
      rw [← abelianArithmetic_map p x q y f h, ha]
      exact b.property
    exact ⟨⟨a, he⟩, Subtype.ext ha⟩

/-- A morphism from a geometrically connected scheme induces an isomorphism
on the arithmetic abelianizations exactly when it does on the geometric parts. -/
theorem abelianGeometricHom_bijective_iff [GeometricallyConnected p] :
    Function.Bijective (abelianGeometricHom p x q y f h) ↔ Function.Bijective π :=
  and_congr (abelianGeometricHom_injective_iff p x q y f h)
    (abelianGeometricHom_surjective_iff p x q y f h)

end AlgebraicGeometry.FiniteEtale
