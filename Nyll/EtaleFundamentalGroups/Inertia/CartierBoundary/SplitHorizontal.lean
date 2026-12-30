/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Inertia
public import Nyll.SchemeTheory.Morphisms.SplitBoundary
import Nyll.SchemeTheory.Morphisms.ArithmeticFlat

/-! # Split sections in the boundary are horizontal over the integers -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

variable {X S A : Scheme.{u}} (r : S ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsDominant r] [IsIntegral S] {f : X ⟶ S} {j : A ⟶ X}

include r in
/-- Every component of the divisor complementary to a split open
has a generic residue field of characteristic zero. -/
theorem charZero_of_splitBoundary (h : HasSplitBoundary f j)
    (D : X.EffectiveCartierDivisor) (e : A ≅ D.val.supportComplement.toScheme)
    (he : e.hom ≫ D.val.supportComplement.ι = j) (E : Component D) :
    CharZero (X.residueField (componentPoint D E)) := by
  let x := componentPoint D E
  have hr : Set.range j = (D.val.support : Set X)ᶜ := by
    rw [← he]
    change Set.range (D.val.supportComplement.ι ∘ e.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr e.hom.surjective,
      Set.image_univ, Scheme.Opens.range_ι]
    rfl
  have hs : x ∉ Set.range j := by
    rw [hr, Set.notMem_compl_iff, ← D.val.range_subschemeι]
    exact ⟨_, rfl⟩
  obtain ⟨n, t, ht⟩ := h
  obtain ⟨i, y, hy⟩ := ht x hs
  have hm : t.point i (genericPoint S) ∈ Set.range D.val.subschemeι := by
    rw [D.val.range_subschemeι]
    have hp : (Set.range j)ᶜ = ((D.val.support : Set X)ᶜ)ᶜ :=
      congrArg (fun U : Set X ↦ Uᶜ) hr
    rw [compl_compl] at hp
    exact hp.le (t.mem i (genericPoint S))
  obtain ⟨v, hv⟩ := hm
  let w : genericPoints D.val.subscheme := genericPoints.ofComponent E
  have hsp : v ⤳ w.val := by
    apply D.val.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    rw [hv]
    change _ ⤳ x
    rw [← hy]
    exact (genericPoint_specializes _).map (t.point i).continuous
  have hev : v = w.val :=
    (hsp.antisymm (specializes_iff_closure_subset.mpr
      (w.property.2 isIrreducible_singleton.closure hsp.closure_subset))).eq
  have hx : x = t.point i (genericPoint S) :=
    (congrArg D.val.subschemeι hev.symm).trans hv
  have hfx : f x = genericPoint S := by
    rw [hx, ← Scheme.Hom.comp_apply, t.over]
    rfl
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f ≫ r)
  apply charZero_of_nonclosed_integer_image φ (IsLocalRing.closedPoint _)
  rw [hφ]
  change ¬IsClosed ({r (f (X.fromSpecResidueField x (IsLocalRing.closedPoint _)))} :
    Set (Spec (.of (ULift.{u} ℤ))))
  have ha : X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) = x :=
    X.fromSpecResidueField_apply x _
  rw [ha, hfx]
  exact r.arithmetic_generic_nonclosed

end EtaleFundamentalGroups.CartierBoundary
