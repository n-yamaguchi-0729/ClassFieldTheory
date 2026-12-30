/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.ConstructibleGenericOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Shrinking the target of a quasi-finite morphism -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] (g : X ⟶ Y)
    [LocallyQuasiFinite g]

/-- Over the generic point, a discrete fibre contains at most the
generic point of an irreducible source. -/
theorem eq_genericPoint_of_map_genericPoint {x : X} (hx : g x = genericPoint Y) :
    x = genericPoint X := by
  have hs := (genericPoint_specializes x).map g.continuous
  rw [hx] at hs
  have h : g (genericPoint X) = genericPoint Y :=
    Inseparable.eq (hs.antisymm (genericPoint_specializes _))
  have : DiscreteTopology (g ⁻¹' {genericPoint Y}) :=
    isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton _)
  have ht : Specializes (⟨genericPoint X, h⟩ : g ⁻¹' {genericPoint Y}) ⟨x, hx⟩ :=
    (subtype_specializes_iff _ _).mpr (genericPoint_specializes x)
  exact congrArg Subtype.val (specializes_iff_eq.mp ht).symm

/-- A nonempty open in the source contains the entire preimage of a
nonempty open in the target. -/
theorem exists_generic_open_preimage_le [LocallyOfFinitePresentation g] [QuasiCompact g]
    [NoetherianSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ V : Y.Opens, genericPoint Y ∈ V ∧ g ⁻¹ᵁ V ≤ U := by
  obtain ⟨a, ha⟩ := hU
  have h : genericPoint Y ∉ g '' (U : Set X)ᶜ := by
    rintro ⟨x, hx, he⟩
    have he' := g.eq_genericPoint_of_map_genericPoint he
    exact hx (he'.symm ▸ (genericPoint_specializes a).mem_open U.isOpen ha)
  have hc := ((NoetherianSpace.isCompact (U : Set X)).isConstructible U.isOpen).compl
  obtain ⟨V, hv, hd⟩ := g.exists_generic_open_disjoint_image hc (genericPoint_spec Y) h
  exact ⟨V, hv, fun x hx ↦ by
    by_contra h'
    exact Set.disjoint_left.mp hd hx (Set.mem_image_of_mem g h')⟩

end AlgebraicGeometry.Scheme.Hom
