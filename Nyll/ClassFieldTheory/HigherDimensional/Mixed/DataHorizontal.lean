/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MarkedInert

/-! # Effectivity after finite étale trivialization in the arithmetic case

We use one marked horizontal curve for each finite set of tests. A fixed
finite list of Frobenius representatives forces the resulting subgroup of
the given finite quotient to be independent of the additional marked points. -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.ProC.OpenNormalSubgroup

namespace IsCoveringDatum

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X} (h : IsCoveringDatum p D)
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (hn : D.KilledBy N)

local notation "δ" => quotientProj N

include h hn in
omit [LocallyOfFiniteType p] in
/-- Inertness in the trivializing quotient allows us to descend the curve
subgroup. The descended quotient agrees with the datum at every point
that admits a rational lift to the normalization. -/
theorem descend (C : ClosedCurve p) (s : fiber (C.model.generic ≫ C.inclusion) ≅ fiber z)
    (hs : Function.Surjective (pullbackQuotient δ C.inclusion C.model.generic s)) :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧
      (D.pull C.inclusion).Fits (coverSubgroup M C.inclusion C.model.generic s) := by
  let f := (pullbackQuotient δ C.inclusion C.model.generic s).toMonoidHom
  let H := (h.curve C).toSubgroup
  have hk : f.ker ≤ H := by
    have he := SplittingRule.Fits.le (h.fits_curve C)
      (dense_fieldFrobeniusElements_normal C.base _)
      (SplittingRule.KilledBy.pull hn C.inclusion C.model.generic s)
    intro a ha
    exact he ((QuotientGroup.eq_one_iff
      (s.conjAut (fundamentalGroupHom C.inclusion C.model.generic a))).mp ha)
  let K : OpenNormalSubgroup (π₁ᵉᵗ(z) ⧸ N.toSubgroup) :=
    { toOpenSubgroup := ⟨H.map f, isOpen_discrete _⟩
      isNormal' := Subgroup.Normal.map (h.curve C).isNormal' f hs }
  let M := ProCGroups.OpenNormalSubgroup.comap (δ).toMonoidHom (δ).continuous K
  refine ⟨M, ?_, ?_⟩
  · intro a ha
    change δ a ∈ K
    rw [show δ a = 1 from (QuotientGroup.eq_one_iff _).mpr ha]
    exact K.toSubgroup.one_mem
  · have he : coverSubgroup M C.inclusion C.model.generic s = h.curve C := by
      ext a
      change a ∈ (H.map f).comap f ↔ a ∈ H
      rw [Subgroup.comap_map_eq_self hk]
    intro E _ _ x a ha
    rw [he]
    exact h.fits_curve C x ha

variable [IsAffine X] [IsDominant p] (hX : IsRegular X)

include h hn hX in
private theorem fits_finite_set (S : Set X) (hS : S.Finite) :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
        Set.range x ⊆ S → IsFieldFrobenius z x g → (g ∈ M ↔ D.splits x) := by
  have := isNormal_of_isRegular X hX
  let T : Set (closedPoints X) := Subtype.val ⁻¹' S
  have : Finite T := hS.preimage Subtype.val_injective.injOn
  obtain ⟨C, _, hi, hl⟩ := exists_marked_inert_horizontal p (p.arithmetic_regular_iff.mp hX) T δ
    (quotientProj_surjective N)
  let w := C.model.generic
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  obtain ⟨M, hm, he⟩ := h.descend hn C s (hi w s)
  refine ⟨M, hm, ?_⟩
  intro E _ _ x g hx hg
  obtain ⟨v, b, hb, hv⟩ := fieldPoint_factor (p := p) x
  have hv' : v ∈ T := show v.val ∈ S by rw [hv]; exact hx (Set.mem_range_self _)
  obtain ⟨y, hy⟩ := hl ⟨v, hv'⟩
  have hy' : (b ≫ y) ≫ C.inclusion = x := by rw [Category.assoc, hy, hb]
  obtain ⟨a, ha⟩ := exists_fieldFrobenius w (b ≫ y)
  have hf := (ha.map C.inclusion).conjAut z s
  have hs := he _ ha
  rw [SplittingRule.pull_splits, hy'] at hs
  rw [hy'] at hf
  exact (hg.mem_iff hf M).trans hs

include h hn hX in
theorem effective_of_killed_horizontal :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧ D.Fits M := by
  have := isNormal_of_isRegular X hX
  obtain ⟨S, hS, hr⟩ := exists_finite_frobenius_representatives δ
    (dense_fieldFrobeniusElements p z) (quotientProj_surjective N)
  obtain ⟨M, hm, he⟩ := h.fits_finite_set hn hX S hS
  refine ⟨M, hm, ?_⟩
  intro E _ _ x g hg
  obtain ⟨M', hm', he'⟩ := h.fits_finite_set hn hX _ (hS.union (Set.finite_range x))
  obtain ⟨F, _, _, y, a, hy, ha, hag⟩ := hr (δ g)
  exact (mem_iff_of_quotient_eq hm hag.symm).trans ((he y hy ha).trans
    ((he' y (hy.trans Set.subset_union_left) ha).symm.trans
      ((mem_iff_of_quotient_eq hm' hag).trans (he' x Set.subset_union_right hg))))

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
