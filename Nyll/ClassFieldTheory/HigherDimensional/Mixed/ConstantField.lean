/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Artin
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # Independence of the field of constants for the entire open curve group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian Topology AlgebraicGeometry.FiniteEtale

variable {k l : Type u} [Field k] [Field l] [Finite k] [Finite l]
    {T : Scheme.{u}} [IsIntegral T]
    (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : T ⟶ Spec (.of l)) [IsCurve l d] [SmoothOfRelativeDimension 1 d]

omit [IsIntegral T] [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    [IsCurve l d] [SmoothOfRelativeDimension 1 d] in
private theorem scaled_degree (i : Spec (.of k) ⟶ Spec (.of l)) (hi : c ≫ i = d) :
    ∃ n : ℕ, 0 < n ∧ ZeroCycle.degree d = n • ZeroCycle.degree c := by
  let : Algebra l k := (Spec.preimage i).hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap l k)) = i := Spec.map_preimage _
  have : Module.Finite l k := .of_finite
  refine ⟨Module.finrank l k, Module.finrank_pos, ?_⟩
  rw [← hi, ← he]
  exact ZeroCycle.degree_comp_specMap k c

omit [IsIntegral T] in
private theorem scaled_embedding {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ T)
    (n : ℕ) (hn : 0 < n) :
    IsClosedEmbedding ((curveArtin c z).prod (n • curveDegree c)) := by
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  apply isClosedEmbedding_with_degree _ (continuous_curveArtin c z) (injective_curveArtin c z)
  · exact (continuous_curveDegree c).const_smul n
  have he : (n • curveDegree c).ker = (curveDegree c).ker := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.smul_apply, nsmul_eq_mul,
      mul_eq_zero, Int.natCast_eq_zero, hn.ne', false_or]
  rw [he]
  exact isCompact_curveDegree_ker c

/-- The identity on cycles extends in both directions, with the same
topology even though the two arithmetic degrees differ by the constant degree. -/
theorem exists_constantEquiv (i : Spec (.of k) ⟶ Spec (.of l)) (hi : c ≫ i = d) :
    ∃ e : CurveClasses c ≃ₜ+ CurveClasses d, ∀ a, e (curveCycles c a) = curveCycles d a := by
  let z := T.genericExtensionMorphism (SeparableClosure T.functionField)
  obtain ⟨n, hn, he⟩ := scaled_degree c d i hi
  let P := (curveArtin c z).prod (n • curveDegree c)
  let Q := (curveArtin d z).prod (curveDegree d)
  have hp : IsClosedEmbedding P := scaled_embedding c z n hn
  have hq : IsClosedEmbedding Q := isClosedEmbedding_curvePair d z
  have h (a : ZeroCycle T) : P (curveCycles c a) = Q (curveCycles d a) := by
    apply Prod.ext
    · change curveArtin c z (curveCycles c a) = curveArtin d z (curveCycles d a)
      rw [curveArtin_curveCycles, curveArtin_curveCycles]
      refine DFunLike.congr_fun ?_ a
      apply ZeroCycle.hom_ext
      intro x
      rw [HigherDimensionalClassFieldTheory.artin_point,
        HigherDimensionalClassFieldTheory.artin_point]
    · change (n • curveDegree c) (curveCycles c a) = curveDegree d (curveCycles d a)
      rw [AddMonoidHom.smul_apply, ← AddMonoidHom.comp_apply, curveDegree_cycles,
        ← AddMonoidHom.comp_apply, curveDegree_cycles, he, AddMonoidHom.smul_apply]
  obtain ⟨f, ⟨hf, hfc, hf'⟩, -⟩ := existsUnique_lift_of_dense (curveCycles c)
    (curveCycles_dense c) (curveCycles d) Q hq P hp.continuous h
  obtain ⟨g, ⟨hg, -, hg'⟩, -⟩ := existsUnique_lift_of_dense (curveCycles d)
    (curveCycles_dense d) (curveCycles c) P hp Q hq.continuous (fun a ↦ (h a).symm)
  let e : CurveClasses c ≃+ CurveClasses d :=
    { f with
      invFun := g
      left_inv := fun x ↦ hp.injective ((hg' _).trans (hf' x))
      right_inv := fun y ↦ hq.injective ((hf' _).trans (hg' y)) }
  exact ⟨⟨e, hf, hg⟩, hfc⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
