/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundChart

/-! # A common trace exponent on finitely many principal opens -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y : Scheme.{u}} {U V W : X.Opens} (p : Y ⟶ U.toScheme)
    (f : Γ(X, V))

local notation "A" => X.presheaf.obj (Opposite.op V)
local notation "D" => X.presheaf.obj (Opposite.op (X.basicOpen f))
/-- Section ring of the inverse image of a principal trace chart. -/
abbrev traceSectionRing : CommRingCat.{u} :=
  Γ(Y, (p ≫ U.ι) ⁻¹ᵁ X.basicOpen f)

local notation "B" => traceSectionRing p f
local notation "q" => CommRingCat.Hom.hom (Scheme.Hom.app (p ≫ U.ι) (X.basicOpen f))

/-- The section algebra on a principal chart contains an element integral
over the ambient chart, with trace the given power of its local equation. -/
def HasIntegralTrace (N : ℕ) : Prop :=
  letI := (q).toAlgebra
  letI := ((q).comp (algebraMap A D)).toAlgebra
  ∃ b : B, IsIntegral A b ∧ Algebra.trace D B b = algebraMap A D (f ^ N)

variable {p f}

/-- Further powers can be absorbed by multiplying the witness by an
integral scalar from the ambient chart. -/
theorem HasIntegralTrace.mono {m n : ℕ} (h : HasIntegralTrace p f m)
    (hmn : m ≤ n) : HasIntegralTrace p f n := by
  let := (q).toAlgebra
  let := ((q).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨b, hb, ht⟩ := h
  refine ⟨f ^ (n - m) • b, hb.smul _, ?_⟩
  rw [LinearMap.map_smul_of_tower, ht, Algebra.smul_def, ← map_mul,
    ← pow_add, Nat.sub_add_cancel hmn]

variable [Surjective p]

/-- Surjectivity makes the section algebra nonzero on every selected chart. -/
theorem TraceChart.nontrivial (h : TraceChart p f) : Nontrivial B := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨y, hy⟩ := p.surjective ⟨x, h.le hx⟩
  have : Nonempty ((p ≫ U.ι) ⁻¹ᵁ X.basicOpen f) := by
    refine ⟨⟨y, Scheme.Hom.mem_preimage _ |>.mpr ?_⟩⟩
    rw [Scheme.Hom.comp_apply, hy]
    exact hx
  infer_instance

variable [IsFiniteEtale p]

/-- The integral trace witness on one principal neighbourhood. -/
theorem TraceChart.exists_integral_trace (h : TraceChart p f) :
    ∃ N, HasIntegralTrace p f N := by
  let := (q).toAlgebra
  let := ((q).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away f D := h.affine.isLocalization_basicOpen f
  obtain ⟨_, hfin, het⟩ := finiteEtale_sections_of_le p (h.affine.basicOpen f) h.le
  have : Module.Finite D B := RingHom.finite_algebraMap.mp hfin
  have : Algebra.Etale D B := RingHom.etale_algebraMap.mp het
  have : Module.Free D B := h.free
  have : Nontrivial B := h.nontrivial
  exact exists_integral_trace_pow A D B f

variable (p)

/-- A single exponent works simultaneously over a finite principal cover
of the part of the affine chart under the finite étale surjection. -/
theorem exists_trace_cover (hV : IsAffineOpen V) (hU : W ≤ U) (h : W ≤ V)
    (hc : IsCompact (W : Set X)) :
    ∃ (s : Finset Γ(X, V)) (N : ℕ),
      (∀ f ∈ s, TraceChart p f ∧ HasIntegralTrace p f N) ∧
      (⨆ f ∈ s, X.basicOpen f) = W := by
  classical
  obtain ⟨s, hs, he⟩ := exists_finite_traceCharts p hV hU h hc
  choose n hn using fun a : s => (hs a.val a.property).exists_integral_trace
  refine ⟨s, Finset.univ.sup n, fun a ha => ⟨hs a ha, ?_⟩, he⟩
  exact (hn ⟨a, ha⟩).mono (Finset.le_sup (Finset.mem_univ _))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
