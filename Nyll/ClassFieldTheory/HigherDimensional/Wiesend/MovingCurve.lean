/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.IncidentCurve
public import Nyll.SchemeTheory.Morphisms.SmoothProjectiveChart
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.IncidentOpen

/-! # Moving a point to an arbitrary nonempty open by normalized curves -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p]

/-- A normalized closed curve meeting a given nonempty open can be
made to pass through a specified point after an extension of degree
coprime to any prescribed modulus. -/
theorem exists_incident_meeting (hd : 0 < topologicalKrullDim X)
    (U : X.Opens) (hu : (U : Set X).Nonempty) (x : Spec (.of E) ⟶ X)
    (m : ℕ) (hm : 0 < m) :
    ∃ (C : ClosedCurve p) (F : Type u) (_ : Field F) (_ : Finite F) (_ : Algebra E F)
      (y : Spec (.of F) ⟶ C.normalized), (C.inclusion ⁻¹' U).Nonempty ∧
      y ≫ C.inclusion = Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫ x ∧
      Nat.Coprime (Module.finrank E F) m := by
  obtain ⟨P, r, A, j, g, _, _, hr, hdP, _, _, _, _, -, hx⟩ :=
    exists_etale_projective_chart p hd (x default)
  have hx' : Set.range x ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let v := IsOpenImmersion.lift j x hx'
  have hnu : ((j ⁻¹ᵁ U : A.Opens) : Set A).Nonempty :=
    ((U.isOpen.dense hu).preimage j.isOpenMap).nonempty
  obtain ⟨n, B, i, _, hc, _, hs, hl, hD⟩ :=
    exists_curve_etale_chart_meeting r hr hdP g _ hnu v m hm
  obtain ⟨F, _, _, _, u, hu', hn⟩ := hl v Set.Subset.rfl
  obtain ⟨V, w, _, _, hV, hw⟩ := exists_integral_open_through (i ≫ g ≫ r) u
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ j ≫ p)
  have : IsAffine B := isAffine_of_isAffineHom i
  have : IsNoetherian B := ⟨⟩
  obtain ⟨C, f, hf⟩ := exists_normalized_closure p (V.ι ≫ i ≫ j) hV
  refine ⟨C, F, inferInstance, inferInstance, inferInstance, w ≫ f, ?_, ?_, hn.symm ▸ hc⟩
  · obtain ⟨b, hb', hb⟩ := hD.exists_mem_open V.isOpen ⟨V.ι (w default), (w default).property⟩
    refine ⟨f ⟨b, hb⟩, ?_⟩
    change (f ≫ C.inclusion) (⟨b, hb⟩ : V.toScheme) ∈ U
    rw [hf]
    exact hb'
  · rw [Category.assoc, hf, ← Category.assoc, hw, ← Category.assoc, hu', Category.assoc]
    rw [show v ≫ j = x from IsOpenImmersion.lift_fac _ _ _]

end HigherDimensionalClassFieldTheory.Wiesend
