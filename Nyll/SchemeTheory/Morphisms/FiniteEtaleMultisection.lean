/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-! # Finite étale multisections after shrinking the base -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {W V E : Scheme.{u}}

/-- On a smooth scheme over a field each point has an affine integral neighborhood. -/
theorem Smooth.exists_isAffineOpen_isIntegral_nhd (p : E ⟶ Spec (.of k))
    [Smooth p] (x : E) :
    ∃ A : E.Opens, x ∈ A ∧ IsAffineOpen A ∧ IsIntegral A.toScheme := by
  obtain ⟨Ω, hx, hΩ⟩ := Smooth.exists_isOpen_isIrreducible_nhd p x
  have : IrreducibleSpace (Ω : Scheme.{u}) := isIrreducible_iff_irreducibleSpace.mp hΩ
  have : IsIntegral (Ω : Scheme.{u}) := isIntegral_of_smooth_of_preconnectedSpace (Ω.ι ≫ p)
  obtain ⟨A, hA, hxA, hAΩ⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty (A : Scheme.{u}) := ⟨⟨x, hxA⟩⟩
  have hI := isIntegral_of_isOpenImmersion (E.homOfLE (show A ≤ Ω from hAΩ))
  exact ⟨A, hxA, hA, hI⟩

/-- Restricting a quasi-compact étale morphism between integral schemes to a dense open
makes it a surjective finite étale cover. -/
theorem exists_dense_open_finite_etale_surjective [IsIntegral W] [IsIntegral E]
    (q : E ⟶ W) [Etale q] [QuasiCompact q] :
    ∃ U : W.Opens, Dense (U : Set W) ∧ IsIntegral (q ⁻¹ᵁ U).toScheme ∧
      IsFinite (q ∣_ U) ∧ Surjective (q ∣_ U) := by
  obtain ⟨U, hU, hfin⟩ := exists_dense_open_isFinite_of_quasiFinite q
  obtain ⟨_, hu, x, rfl⟩ := hU.exists_mem_open q.isOpenMap.isOpen_range (Set.range_nonempty _)
  have : Nonempty (q ⁻¹ᵁ U).toScheme := ⟨⟨x, hu⟩⟩
  have : Nonempty U.toScheme := ⟨⟨q x, hu⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  refine ⟨U, hU, isIntegral_of_isOpenImmersion (q ⁻¹ᵁ U).ι, hfin, ?_⟩
  exact ⟨Set.range_eq_univ.mp <| IsClopen.eq_univ
    ⟨(q ∣_ U).isClosedMap.isClosed_range, (q ∣_ U).isOpenMap.isOpen_range⟩
    (Set.range_nonempty _)⟩

/-- A smooth morphism with nonempty source and smooth integral base over a field
admits a finite étale multisection with integral source over a nonempty open. -/
theorem exists_finiteEtale_multisection [IsIntegral W] [Nonempty V]
    (p : W ⟶ Spec (.of k)) [Smooth p] (f : V ⟶ W) [Smooth f] :
    ∃ U : W.Opens, (U : Set W).Nonempty ∧ ∃ (B : Scheme.{u}) (b : B ⟶ U.toScheme)
      (s : B ⟶ V), IsIntegral B ∧ IsFinite b ∧ Etale b ∧ Surjective b ∧
        s ≫ f = b ≫ U.ι := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨D, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth f (f x) ⟨x, rfl⟩
  obtain ⟨A, -, hA, hI⟩ :=
    Smooth.exists_isAffineOpen_isIntegral_nhd (D.toBase ≫ p) D.point
  have : IsAffine A.toScheme := hA
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  let q := A.ι ≫ D.toBase
  obtain ⟨U, hU, hJ, hfin, hsur⟩ := exists_dense_open_finite_etale_surjective q
  refine ⟨U, hU.nonempty, _, q ∣_ U, (q ⁻¹ᵁ U).ι ≫ A.ι ≫ g, hJ, hfin,
    inferInstance, hsur, ?_⟩
  rw [Category.assoc, Category.assoc, hg, morphismRestrict_ι]

open CategoryTheory.Limits in
/-- An integral étale neighbourhood restricts to a finite étale multisection
over a nonempty affine open. Its source remains open in the original neighbourhood. -/
theorem exists_affine_open_finiteEtale [IsIntegral W] [IsLocallyNoetherian W]
    [IsIntegral E] (b : E ⟶ W) [Etale b] :
    ∃ A : W.Opens, (A : Set W).Nonempty ∧ IsAffineOpen A ∧ ∃ (D : Scheme.{u})
      (d : D ⟶ A.toScheme) (j : D ⟶ E), IsOpenImmersion j ∧ IsIntegral D ∧
        IsFinite d ∧ Etale d ∧ Surjective d ∧ j ≫ b = d ≫ A.ι := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  obtain ⟨V, hv, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : E.Opens) from trivial)
  have : IsAffine V.toScheme := hv
  have : Nonempty V.toScheme := ⟨⟨x, hx⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let q := V.ι ≫ b
  obtain ⟨U, hu, hI, hf, hs⟩ := exists_dense_open_finite_etale_surjective q
  obtain ⟨w, hw⟩ := hu.nonempty
  obtain ⟨A, ha, hwA, hle⟩ := exists_isAffineOpen_mem_and_subset (show w ∈ U from hw)
  let e := W.homOfLE (show A ≤ U from hle)
  let d := pullback.snd (q ∣_ U) e
  let i := pullback.fst (q ∣_ U) e
  have : Nonempty ↥(pullback (q ∣_ U) e) := by
    obtain ⟨y, -⟩ := d.surjective ⟨w, hwA⟩
    exact ⟨y⟩
  refine ⟨A, ⟨w, hwA⟩, ha, pullback (q ∣_ U) e, d, i ≫ (q ⁻¹ᵁ U).ι ≫ V.ι, inferInstance,
    isIntegral_of_isOpenImmersion i, inferInstance, inferInstance, inferInstance, ?_⟩
  have he : e ≫ U.ι = A.ι := Scheme.homOfLE_ι _ _
  rw [Category.assoc, Category.assoc]
  change i ≫ (q ⁻¹ᵁ U).ι ≫ q = d ≫ A.ι
  rw [← morphismRestrict_ι, ← Category.assoc,
    show i ≫ (q ∣_ U) = d ≫ e from pullback.condition, Category.assoc, he]

end AlgebraicGeometry
