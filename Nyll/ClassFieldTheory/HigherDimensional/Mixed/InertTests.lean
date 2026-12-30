/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataHorizontal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.InertCurve
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification

/-! # Marked inert curves in both characteristics -/

public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

variable [IsIntegral X] [IsAffine X] (p) (hX : IsRegular X)
    {z : Spec (.of Ω) ⟶ X}
    {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)

include p hX hs in
/-- On a fixed nonempty open, arbitrary finite sets of points can be
tested on one normalized curve with full monodromy. The common degree
of the residue extensions may be chosen prime to any given integer. -/
theorem exists_inert_tests (hd : 0 < topologicalKrullDim X) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ S : Set X, S.Finite → S ⊆ U →
      ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (C : ClosedCurve p), n.Coprime m ∧
        C.inclusion.LiftsFiniteFieldPoints S n ∧
        ∀ {F : Type u} [Field F] [IsSepClosed F] (w : Spec (.of F) ⟶ C.normalized)
          (s : fiber (w ≫ C.inclusion) ≅ fiber z),
          Function.Surjective (pullbackQuotient δ C.inclusion w s) := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
    let b := specULiftZIsTerminal.from (Spec (.of k))
    have : LocallyOfFiniteType (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
    have : QuasiCompact (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
    have : IsSeparated (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
    have := locallyOfFiniteType_of_comp c b
    have := QuasiCompact.of_comp c b
    have := IsSeparated.of_comp c b
    have := smooth_of_isRegular_of_perfectField k c hX
    obtain ⟨B, j, _, _, hl⟩ := exists_marked_normalized_open c hd
    obtain ⟨A, hA, hr⟩ := representatives_in_open c δ hs j
    let U : X.Opens := ⟨Set.range j, j.isOpenMap.isOpen_range⟩
    obtain ⟨v, hv⟩ := Set.range_nonempty j
    refine ⟨U, (genericPoint_specializes v).mem_open U.isOpen hv, ?_⟩
    intro S hS hSU m hm
    let T := A ∪ j ⁻¹' S
    have hf : T.Finite := hA.union (hS.preimage j.isOpenEmbedding.injective.injOn)
    obtain ⟨n, C, _, hn, ht⟩ := hl hf (m * Nat.card G) (Nat.mul_pos hm Nat.card_pos)
    obtain ⟨hm', hc'⟩ := Nat.coprime_mul_iff_right.mp hn
    have h₁ : S ⊆ j '' T :=
      (Set.image_preimage_eq_of_subset hSU).ge.trans (Set.image_mono Set.subset_union_right)
    have h₂ : j '' A ⊆ j '' T := Set.image_mono Set.subset_union_left
    refine ⟨n, (geometricIndex p c).symm C, hm', fun x hx => ht x (hx.trans h₁), ?_⟩
    exact fun w s => hr.surjective hc' (f := C.inclusion) (fun x hx => ht x (hx.trans h₂)) w s
  have := dominant_of_nonclosed_integer_image p _ hc
  have := isNormal_of_isRegular X hX
  refine ⟨⊤, trivial, ?_⟩
  intro S hS _ m _
  let T : Set (closedPoints X) := Subtype.val ⁻¹' S
  have : Finite T := hS.preimage Subtype.val_injective.injOn
  obtain ⟨C, _, hi, hl⟩ := exists_marked_inert_horizontal p (p.arithmetic_regular_iff.mp hX) T δ hs
  refine ⟨1, C, Nat.coprime_one_left _, ?_, hi⟩
  intro E _ _ x hx
  obtain ⟨v, a, ha, hv⟩ := fieldPoint_factor (p := p) x
  have hv' : v ∈ T := show v.val ∈ S by rw [hv]; exact hx (Set.mem_range_self _)
  obtain ⟨y, hy⟩ := hl ⟨v, hv'⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    Spec.algebraMap E E ≫ a ≫ y, ?_, Module.finrank_self E⟩
  rw [Category.assoc, Category.assoc, hy, ha]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
