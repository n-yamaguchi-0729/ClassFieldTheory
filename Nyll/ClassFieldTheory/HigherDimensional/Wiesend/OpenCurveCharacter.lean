/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Compatibility
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DiscreteImage
public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricOpenSubgroup
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Torsion characters on an open curve -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- A continuous homomorphism into a discrete torsion group has finite
image on an individual curve. -/
theorem finite_curve_character (ht : IsAddTorsion T) (φ : CurveClasses c →+ T)
    (hφ : Continuous φ) : Finite (CurveClasses c ⧸ φ.ker) := by
  have ho : IsOpen (φ.ker : Set (CurveClasses c)) := (isOpen_discrete ({0} : Set T)).preimage hφ
  apply (finite_curve_quotient_iff c φ.ker ho).mpr
  have := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  let x : closedPoints X := ⟨y, hy⟩
  obtain ⟨n, hn, he⟩ := (ht (φ (curvePoint c x))).exists_nsmul_eq_zero
  rw [← map_nsmul] at he
  intro hbot
  have hm : curveDegree c (n • curvePoint c x) ∈ φ.ker.map (curveDegree c) := ⟨_, he, rfl⟩
  rw [hbot, AddSubgroup.mem_bot, map_nsmul, curveDegree_point, nsmul_eq_mul] at hm
  exact (mul_pos (Int.natCast_pos.mpr hn)
    (Int.natCast_pos.mpr (c.residueDegree_pos_of_closed x))).ne' hm

variable (z : Spec (.of L) ⟶ X)

/-- The unbounded torsion target used for the existence theorem.
No choice of modulus is needed on this curve. -/
theorem existsUnique_curveCharacter (ht : IsAddTorsion T) (φ : CurveClasses c →+ T)
    (hφ : Continuous φ) :
    ∃! ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T,
      Continuous ψ ∧ ψ.comp (curveArtin c z) = φ := by
  have := finite_curve_character c ht φ hφ
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have hδ := degree_of_dense_cycles c z (curveCycles c) (curveCycles_dense c)
    (curveDegree c) (continuous_curveDegree c) (curveDegree_cycles c) (curveArtin c z)
    (continuous_curveArtin c z) (AddMonoidHom.ext (curveArtin_curveCycles c z))
  exact existsUnique_geometric_extension (curveDegree c) (curveArtin c z) (profiniteDegree c z)
    hδ (continuous_curveArtin c z) (injective_curveArtin c z) (dense_curveArtin c z)
    (isCompact_curveDegree_ker c) φ hφ

end HigherDimensionalClassFieldTheory.Wiesend
