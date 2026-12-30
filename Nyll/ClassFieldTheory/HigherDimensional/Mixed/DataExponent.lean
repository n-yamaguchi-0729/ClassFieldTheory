/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AbelianDatum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertTests
public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryBound
public import Nyll.ProCGroups.Abelian.DenseFibre

/-! # Propagation of exponent bounds from one Frobenius class -/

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

open ProCGroups.ProC.OpenNormalSubgroup ProCGroups.Abelian

variable [IsIntegral X] (hX : IsRegular X)

include hX in
/-- A uniform bound on any nonempty open propagates to the boundary.
This does not need abelianity of the curve quotients. -/
theorem IsCoveringDatum.exponent_of_open (h : IsCoveringDatum p D) (U : X.Opens)
    (hu : genericPoint X ∈ U) {n : ℕ}
    (ho : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X),
      Set.range x ⊆ U → D.After n x) : D.Exponent n := by
  intro E _ _ x
  obtain ⟨v, b, hb, hv⟩ := fieldPoint_factor (p := p) x
  by_cases he : v.val = genericPoint X
  · refine ho x ?_
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (genericPoint _), ← hv, he]
    exact hu
  obtain ⟨C, y, hy, hvu⟩ := exists_incident_meeting p v he
    (p.arithmetic_regular_iff.mp hX v) U hu
  let w := C.model.generic
  have hd := dense_frobenius_on_open C.base w (C.inclusion ⁻¹ᵁ U) hvu
  have ha : ∀ a : π₁ᵉᵗ(w), a ^ n ∈ h.curve C := by
    intro a
    refine closure_minimal (t := (fun g => g ^ n) ⁻¹' (h.curve C : Set π₁ᵉᵗ(w))) ?_
      ((h.curve C).toOpenSubgroup.isClosed.preimage (continuous_id.pow n)) (hd a)
    rintro g ⟨F, _, _, z, hz, hg⟩
    apply (SplittingRule.Fits.after_iff (h.fits_curve C) z hg n).mp
    rw [SplittingRule.after_pull]
    apply ho
    rintro _ ⟨t, rfl⟩
    exact hz (Set.mem_range_self t)
  obtain ⟨g, hg⟩ := exists_fieldFrobenius w (b ≫ y)
  have ht := (SplittingRule.Fits.after_iff (h.fits_curve C) _ hg n).mpr (ha g)
  rwa [SplittingRule.after_pull, Category.assoc, hy, hb] at ht

namespace AbelianDatum

variable (h : AbelianDatum p D) {z : Spec (.of Ω) ⟶ X}
    {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ) (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → δ g = c → D.After r x)

include h hb in
omit [LocallyOfFiniteType p] [Finite G] in
theorem exponent_on_inert (C : ClosedCurve p) (s : fiber (C.model.generic ≫ C.inclusion) ≅ fiber z)
    (hi : Function.Surjective (pullbackQuotient δ C.inclusion C.model.generic s)) :
    (D.pull C.inclusion).Exponent (Nat.card G * r) := by
  let w := C.model.generic
  let f := pullbackQuotient δ C.inclusion w s
  let H := h.curve C
  let : CommGroup (π₁ᵉᵗ(w) ⧸ H.toSubgroup) :=
    { mul_comm := (h.comm C).is_comm.comm }
  let χ := quotientProj H
  have hd := dense_fieldFrobeniusElements_normal C.base w
  obtain ⟨t, ht⟩ := hi c
  apply (SplittingRule.Fits.exponent_iff (h.fits_curve C) hd _).mpr
  intro a
  apply (quotientProj_eq_one_iff (U := H)).mp
  rw [map_pow]
  apply pow_card_mul_eq_one_of_dense_fibre hd f χ t
  rintro b ⟨E, _, _, x, hx⟩ he
  rw [← map_pow]
  apply quotientProj_eq_one_iff.mpr
  apply (SplittingRule.Fits.after_iff (h.fits_curve C) x hx r).mp
  rw [SplittingRule.after_pull]
  exact hb _ _ ((hx.map C.inclusion).conjAut z s) (he.trans ht)

include hX h hs hb in
/-- The exponent is bounded everywhere by the order of the auxiliary
quotient times the bound on one Frobenius class (Theorem 5.1, Claim 6). -/
theorem exponent_of_fibre [IsAffine X] (hd : 0 < topologicalKrullDim X) :
    D.Exponent (Nat.card G * r) := by
  obtain ⟨U, hu, ht⟩ := exists_inert_tests p hX δ hs hd
  apply h.exponent_of_open hX U hu
  intro E _ _ x hx
  let P := SplittingRule.HasPoints.atPoint h.points x
  let m := Nat.card (π₁ᵉᵗ(ξ₀ E) ⧸ P.toSubgroup)
  obtain ⟨n, C, hn, hl, hi⟩ := ht _ (Set.finite_range x) hx m Nat.card_pos
  obtain ⟨F, _, _, _, y, hy, he⟩ := hl x (Set.Subset.refl _)
  let s := (nonempty_fiber_iso (C.model.generic ≫ C.inclusion) z).some
  have hv := h.exponent_on_inert δ c r hb C s (hi C.model.generic s) y
  rw [SplittingRule.after_pull, hy, SplittingRule.HasPoints.after_extension h.points, he] at hv
  have hm : D.After m x := by
    obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
    exact (SplittingRule.HasPoints.after_iff h.points x hg m).mpr (pow_card_mem_openNormal P g)
  exact (SplittingRule.HasPoints.after_of_coprime h.points x hm hn).mp hv

end AbelianDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
