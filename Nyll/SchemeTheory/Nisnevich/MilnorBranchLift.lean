/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.GenericPreimage
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty

/-! # The map induced by a finite dominant morphism on normalizations

We work with any finite birational model that is normal. This lets us
use the same morphism to transport local symbols when different choices
of normalizations are made for different curves.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order

variable {X Y : Scheme.{u}}

variable {Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsNormal Y] [IsNormal Z] (i : Y ⟶ X) [IsFinite i] (hi : IsBirational i)
    (f : Z ⟶ X) (hf : DenseRange f)

include hi hf in
theorem existsUnique_lift_finite_birational : ∃! g : Z ⟶ Y, g ≫ i = f := by
  have hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite :=
    fun U _ => finite_irreducibleComponents_isOpen_of_irreducibleSpace U.isOpen
  obtain ⟨e, he⟩ := Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational
    hX i (fun U _ => finite_irreducibleComponents_isOpen_of_irreducibleSpace
      (i ⁻¹ᵁ U).isOpen) (fun U _ => hi.morphismRestrict U)
  have hg : ∀ t : genericPoints Z, f t.val ∈ genericPoints X := by
    rintro ⟨t, ht⟩
    change f t ∈ genericPoints X
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ht
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff, ht]
    exact f.map_genericPoint_of_denseRange hf
  obtain ⟨g, h, hu⟩ := Scheme.existsUnique_lift_normalization hX f hg
  refine ⟨g ≫ e.inv, ?_, fun k hk => ?_⟩
  · change (g ≫ e.inv) ≫ i = f
    rw [Category.assoc, ← he, e.inv_hom_id_assoc, h]
  · rw [← hu (k ≫ e.hom) (by
      change (k ≫ e.hom) ≫ X.normalization hX = f
      rw [Category.assoc, he]
      exact hk), Category.assoc,
      e.hom_inv_id, Category.comp_id]

/-- The lift to a chosen normalization, in particular the map between
normalizations for a dominant morphism of integral schemes. -/
def liftFiniteBirational : Z ⟶ Y :=
  (existsUnique_lift_finite_birational i hi f hf).choose

theorem liftFiniteBirational_comp : liftFiniteBirational i hi f hf ≫ i = f :=
  (existsUnique_lift_finite_birational i hi f hf).choose_spec.1

theorem liftFiniteBirational_unique (g : Z ⟶ Y) (hg : g ≫ i = f) :
    g = liftFiniteBirational i hi f hf :=
  (existsUnique_lift_finite_birational i hi f hf).choose_spec.2 g hg

instance [IsFinite f] : IsFinite (liftFiniteBirational i hi f hf) := by
  have : IsFinite (liftFiniteBirational i hi f hf ≫ i) := by
    rw [liftFiniteBirational_comp]
    infer_instance
  exact IsFinite.of_comp _ i

theorem liftFiniteBirational_dense : DenseRange (liftFiniteBirational i hi f hf) := by
  have h : liftFiniteBirational i hi f hf (genericPoint Z) = genericPoint Y := by
    apply i.eq_genericPoint_of_map_genericPoint
    rw [← Scheme.Hom.comp_apply, liftFiniteBirational_comp]
    exact f.map_genericPoint_of_denseRange hf
  exact (show Dense ({genericPoint Y} : Set Y) from
    dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec _))).mono
      (Set.singleton_subset_iff.mpr ⟨_, h⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
