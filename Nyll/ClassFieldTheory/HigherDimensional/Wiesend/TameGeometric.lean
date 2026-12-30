/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FiniteInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimeSupport
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameClassification

/-! # Tame reciprocity for smooth varieties over a finite field -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] (z : Spec (.of Ω) ⟶ X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

section Integral

variable [IsIntegral X]

/-- Tame characters with arbitrary discrete torsion values interpolate.
After passage to a split family and subtraction along a section, only
finitely many primes can occur in the image. -/
theorem interpolates_of_tame (ht : IsAddTorsion T) (θ : Classes p →+ T)
    (hθ : Continuous θ) (hw : wildSubgroup p ≤ θ.ker) :
    Interpolates p θ (𝟙 X) := by
  apply OpenFamilyStep.interpolates p ht θ hθ
  apply SplitFamilyStep.openFamilyStep p ht θ hθ
  intro d _ S Y A _ _ _ _ r _ _ _ f _ _ _ j _ _ hb s hs a ha hσ
  have : Smooth r := SmoothOfRelativeDimension.smooth d r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  obtain ⟨N, hN⟩ := exists_prime_support_bound.{u, v} r f j s hs hb
  let ψ := θ.comp (mapClasses (j ≫ f ≫ r) p a ha)
  have hc : Continuous ψ := hθ.comp (continuous_mapClasses _ _ _ _)
  have hv : wildSubgroup (j ≫ f ≫ r) ≤ ψ.ker :=
    fun _ hx => hw (wildSubgroup_le_comap_mapClasses (j ≫ f ≫ r) p a ha hx)
  apply interpolates_of_mapClasses p (j ≫ f ≫ r) a ha ht θ hθ
  apply etaleTrivial_of_prime_support ht ψ hc hv N
  intro ℓ hn hℓ B _ _ _ _ hB φ hφ hk
  apply hN ℓ hn hℓ hB φ hφ (hv.trans hk)
  intro F _ _ w
  apply AddMonoidHom.mem_ker.mp
  apply hk
  exact (congrArg θ (mapClasses_fieldClass (j ≫ f ≫ r) p a ha (w ≫ s))).trans (hσ w)

/-- A character of the tame class group with values in a discrete torsion
group extends uniquely to the abelian tame fundamental group. -/
theorem tame_extension (ht : IsAddTorsion T) (φ : TameClasses p →+ T) :
    ∃! ψ : Additive (TameAbelian p z) →+ T,
      Continuous ψ ∧ ψ.comp (tameReciprocity p z) = φ := by
  apply tame_extension_of_interpolates p z φ
  apply interpolates_of_tame p ht (φ.comp (tameQuotient p))
    ((continuous_of_discreteTopology (f := φ)).comp (continuous_tameQuotient p))
  intro a ha
  change φ (tameQuotient p a) = 0
  rw [show tameQuotient p a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]

/-- The open subgroup correspondence for subgroups containing principal units. -/
theorem tame_correspondence : TameCorrespondence p z := by
  intro H hw hH
  have := QuotientAddGroup.discreteTopology H.isOpen
  have hi := interpolates_of_tame p (quotient_torsion p H.toAddSubgroup H.isOpen hH)
    (QuotientAddGroup.mk' _) QuotientAddGroup.continuous_mk
    (fun a ha => (QuotientAddGroup.eq_zero_iff a).mpr (hw ha))
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ := hi.extension QuotientAddGroup.continuous_mk z
  exact corresponds_of_extension _ _ (dense_reciprocity p z) ψ hc he

end Integral

/-- The geometric part of Kerz–Schmidt, Theorem 8.3. This includes
exactness, the finite degree-zero isomorphism, the reciprocity
identification for the maximal abelian subcover, the characterization
of tame norm groups and the index criterion. -/
theorem tame_geometric_reciprocity [ConnectedSpace X] :
    let _ : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace p
    TameSequence p z ∧
    (∀ W : FiniteEtale X, ConnectedSpace W.left → TameCover p W →
      ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
        TameCover p V ∧ Nonempty (W ⟶ V) ∧ tameNorm p V = tameNorm p W ∧
        (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
          Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧ TamePointedQuotient z (tameNorm p W) V) ∧
    (∀ N : AddSubgroup (TameClasses p),
      (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ TameCover p V ∧ tameNorm p V = N) ↔
        Finite (TameClasses p ⧸ N)) ∧
    (∀ N : AddSubgroup (TameClasses p),
      Finite (TameClasses p ⧸ N) ↔ N.map (tameDegree p) ≠ ⊥) := by
  have := isIntegral_of_smooth_of_preconnectedSpace p
  have h := (tame_correspondence p z).sequence
  exact ⟨h, fun _ _ ht => ht.maximal_subcover z, h.norm_iff, h.finite_quotient_iff⟩

end HigherDimensionalClassFieldTheory.Wiesend
