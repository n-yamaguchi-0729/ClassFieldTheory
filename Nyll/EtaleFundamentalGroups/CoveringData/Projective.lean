/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Basic
public import Nyll.EtaleFundamentalGroups.Frobenius.InertCurve
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Detecting realizations and their Galois groups -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)}
    (D : CoveringDatum p) (z : Spec (.of Ω) ⟶ X)

/-- On a smooth curve the identity test gives a realization. All other
curve subgroups then agree by Chebotarev. -/
theorem existsUnique_curve [IsSeparated p] [QuasiCompact p]
    [SmoothOfRelativeDimension 1 p] :
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), D.Realizes N := by
  have : SmoothOfRelativeDimension 1 (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
  let N := D.curve (𝟙 X) z
  have hn : D.Realizes N := by
    apply (D.realizes_iff_points N).mpr
    intro E _ _ x s
    simpa only [N, Category.comp_id] using D.compat (𝟙 X) z x s
  exact ⟨N, hn, fun _ h ↦ D.unique_of_dense N (dense_fieldFrobeniusElements_curve p z) h hn⟩

variable {z} {N : OpenNormalSubgroup π₁ᵉᵗ(z)} [Smooth p] (hp : IsProjectiveMorphism p)

include hp in
/-- Uniqueness of a realization on a smooth integral projective variety
over a finite field, without commutativity or boundedness hypotheses. -/
theorem unique_projective {M : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (h : D.Realizes M) (h' : D.Realizes N) : M = N :=
  D.unique_of_dense N (dense_fieldFrobeniusElements_projective p hp z) h h'

include hp in
/-- On a positive-dimensional smooth projective variety the complete
Galois group of a realization is attained on a single test curve. -/
theorem exists_curve_quotient (hd : 0 < topologicalKrullDim X) (h : D.Realizes N) :
    ∃ (C : Scheme.{u}) (_ : IsIntegral C) (i : C ⟶ X) (_ : IsFinite i)
      (_ : SmoothOfRelativeDimension 1 (i ≫ p)) (L : Type u) (_ : Field L)
      (_ : IsSepClosed L) (w : Spec (.of L) ⟶ C),
      Nonempty ((π₁ᵉᵗ(w) ⧸ (D.curve i w).toSubgroup) ≃* (π₁ᵉᵗ(z) ⧸ N.toSubgroup)) := by
  let δ : π₁ᵉᵗ(z) →ₜ* (π₁ᵉᵗ(z) ⧸ N.toSubgroup) :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have hs : Function.Surjective δ := QuotientGroup.mk'_surjective _
  obtain ⟨_, C, i, hC, -, -, -, hi, hsm, -, hsurj⟩ :=
    exists_inert_curve_of_finite_quotient p hp hd δ hs Set.finite_empty 1 Nat.one_pos
  let w := C.genericExtensionMorphism (AlgebraicClosure C.functionField)
  let s := (nonempty_fiber_iso (w ≫ i) z).some
  let f := pullbackQuotient δ i w s
  have he : (D.curve i w).toSubgroup = f.toMonoidHom.ker := by
    rw [← h.2 i w s]
    ext g
    exact (QuotientGroup.eq_one_iff (N := N.toSubgroup)
      (s.conjAut (fundamentalGroupHom i w g))).symm
  exact ⟨C, hC, i, hi, hsm, _, inferInstance, inferInstance, w,
    ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom (hsurj w s))⟩⟩

include hp in
/-- An abelian covering datum cannot have a nonabelian realization
(Kerz–Schmidt, Remark 3.2, in the projective case). -/
theorem abelian_realization (hd : 0 < topologicalKrullDim X)
    (ha : D.IsAbelian) (h : D.Realizes N) :
    IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  obtain ⟨C, _, i, _, _, L, _, _, w, ⟨e⟩⟩ := D.exists_curve_quotient hp hd h
  have := ha i w
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [← map_mul, ← map_mul, mul_comm']

end AlgebraicGeometry.FiniteEtale.CoveringDatum
