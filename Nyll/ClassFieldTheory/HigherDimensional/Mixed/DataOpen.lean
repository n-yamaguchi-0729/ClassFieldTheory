/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CoveringData
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.IncidentCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint
public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular

/-! # Recognition of a realization over a nonempty open -/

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

variable {E : Type u} [Field E] [Finite E]

include p in
omit [QuasiCompact p] [LocallyOfFiniteType p] in
/-- The underlying closed point with the factorization through its residue field. -/
theorem fieldPoint_factor (x : Spec (.of E) ⟶ X) :
    ∃ (v : closedPoints X) (b : Spec (.of E) ⟶ Spec (X.residueField v.val)),
      b ≫ X.fromSpecResidueField v.val = x ∧ v.val = x (genericPoint _) := by
  have := isFinite_fieldPoint p x
  have hc : IsClosed ({x (genericPoint _)} : Set X) := by
    rw [← Set.image_singleton]
    exact x.isClosedMap _ isClosed_singleton
  obtain ⟨b, hb⟩ := x.exists_factor_residue_of_closed_generic hc
  exact ⟨⟨_, hc⟩, b, hb, rfl⟩

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X} {N : OpenNormalSubgroup π₁ᵉᵗ(z)}

include p in
/-- Two finite Galois quotients of a normal scheme have the same kernel
if they give the same splitting tests on a dense open. -/
theorem eq_of_open_tests [IsNormal X] {M : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (U : X.Opens) (hu : genericPoint X ∈ U)
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      Set.range x ⊆ U → IsFieldFrobenius z x g → (g ∈ N ↔ g ∈ M)) : N = M := by
  have hd := dense_frobenius_on_open p z U hu
  apply le_antisymm
  · intro g hg
    by_contra hn
    obtain ⟨a, ⟨F, _, _, x, hx, ha⟩, h₁, h₂⟩ := hd.exists_mem_open
      (N.toOpenSubgroup.isOpen.inter M.toOpenSubgroup.isClosed.isOpen_compl) ⟨g, hg, hn⟩
    exact h₂ ((h x hx ha).mp h₁)
  · intro g hg
    by_contra hn
    obtain ⟨a, ⟨F, _, _, x, hx, ha⟩, h₁, h₂⟩ := hd.exists_mem_open
      (M.toOpenSubgroup.isOpen.inter N.toOpenSubgroup.isClosed.isOpen_compl) ⟨g, hg, hn⟩
    exact h₂ ((h x hx ha).mpr h₁)

namespace IsCoveringDatum

/-- Lemma 3.1(ii) on a regular scheme. This uses an actual rational branch
through each point outside the open, in particular at primes of bad reduction. -/
theorem fits_of_open (h : IsCoveringDatum p D) (hX : IsRegular X)
    (U : X.Opens) (hu : genericPoint X ∈ U)
    (ho : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      Set.range x ⊆ U → IsFieldFrobenius z x g → (g ∈ N ↔ D.splits x)) :
    D.Fits N := by
  intro F _ _ x g hg
  obtain ⟨v, b, hb, hv⟩ := fieldPoint_factor (p := p) x
  by_cases he : v.val = genericPoint X
  · refine ho x ?_ hg
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (genericPoint _), ← hv, he]
    exact hu
  obtain ⟨C, y, hy, hvu⟩ := exists_incident_meeting p v he
    ((p.arithmetic_regular_iff.mp hX) v) U hu
  let w := C.model.generic
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  have hc : coverSubgroup N C.inclusion w s = h.curve C := by
    apply eq_of_open_tests (p := C.base) (C.inclusion ⁻¹ᵁ U) hvu
    intro K _ _ a d ha hd
    refine Iff.trans ?_ (h.fits_curve C a hd).symm
    refine ho (a ≫ C.inclusion) ?_ ((hd.map C.inclusion).conjAut z s)
    rintro _ ⟨u, rfl⟩
    exact ha (Set.mem_range_self u)
  obtain ⟨a, ha⟩ := exists_fieldFrobenius w (b ≫ y)
  have hf := (ha.map C.inclusion).conjAut z s
  have heq := h.fits_curve C (b ≫ y) ha
  rw [SplittingRule.pull_splits, Category.assoc, hy, hb, ← hc] at heq
  rw [Category.assoc, hy, hb] at hf
  exact (hg.mem_iff hf N).trans heq

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
