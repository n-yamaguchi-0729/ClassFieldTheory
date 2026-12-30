/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DivisorArtin
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.GlobalClassFields.RayPowerQuotient
public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricSequence
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Arithmetic cokernel and geometric groups for every ray modulus -/

@[expose] public section

noncomputable section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [HasPrincipalDivisors k K] (m : Modulus k K)

/-- The integer and profinite degrees agree on the image of every ray class. -/
theorem rayAbelianDegree_artin (a : RayClassGroup m) :
    (rayAbelianDegree m (rayClassAbsoluteArtin m a)).toAdd =
      ((normalizedDegree m a).toAdd : ZHat) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) a
  rw [rayClassAbsoluteArtin_mk, rayAbelianDegree_mk, absoluteAbelianDegree_artin]
  rfl

local notation "R" => localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m

/-- The geometric sequence in any topological realization of the ray
group that respects arithmetic degree. The isomorphism on the finite
groups is the restriction of the same Artin homomorphism. -/
theorem geometric_sequence_of_equiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (e : G ≃ₜ* R) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ x, rayAbelianDegree m (e x) = δ x) :
    let ρ := e.symm.toMonoidHom.comp (rayClassAbsoluteArtin m)
    Function.Injective ρ ∧ Function.MulExact ρ (degreeDefect δ) ∧
      Function.Surjective (degreeDefect δ) ∧ Finite δ.toMonoidHom.ker ∧
      ∃ φ : (degree m).ker ≃* δ.toMonoidHom.ker, ∀ a, (φ a).val = ρ a.val := by
  intro ρ
  have hi : Function.Injective ρ := e.symm.injective.comp (rayClassAbsoluteArtin_injective m)
  have hd : DenseRange ρ :=
    e.symm.surjective.denseRange.comp (rayClassAbsoluteArtin_denseRange m) e.symm.continuous
  have he (a : RayClassGroup m) :
      (δ (ρ a)).toAdd = ((normalizedDegree m a).toAdd : ZHat) := by
    rw [← hδ]
    exact (congrArg (fun y ↦ (rayAbelianDegree m y).toAdd)
      (e.apply_symm_apply _)).trans (rayAbelianDegree_artin m a)
  have := finite_degreeZero m
  have hc : IsClosed ((normalizedDegree m).ker.map ρ : Set G) := by
    rw [normalizedDegree_ker]
    exact (Set.toFinite ((degree m).ker : Set _)).image ρ |>.isClosed
  obtain ⟨c, ht⟩ := IdeleClassGroup.exists_positive_normalizedDegree (k := k) (K := K)
  obtain ⟨hex, hs, ψ, hψ⟩ := geometric_sequence (normalizedDegree m) ρ δ he hi hd hc
    (t := QuotientGroup.mk' _ c) ht
  let φ := (MulEquiv.subgroupCongr (normalizedDegree_ker m).symm).trans ψ
  exact ⟨hi, hex, hs, Finite.of_surjective φ φ.surjective, φ, fun a ↦ hψ _⟩

/-- The original absolute Artin ray quotient, with no restriction on the
conductor. The cokernel is ℤ̂/ℤ and the geometric part is finite. -/
theorem rayClass_exact :
    let δ : R →ₜ* Multiplicative ZHat := ⟨rayAbelianDegree m, continuous_rayAbelianDegree m⟩
    Function.MulExact (rayClassAbsoluteArtin m) (degreeDefect δ) ∧
      Function.Surjective (degreeDefect δ) ∧ Finite (rayAbelianDegree m).ker ∧
      ∃ φ : (degree m).ker ≃* (rayAbelianDegree m).ker,
        ∀ a, (φ a).val = rayClassAbsoluteArtin m a.val := by
  intro δ
  have := isClosed_artinRaySubgroup m
  have := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (artinRaySubgroup m) this
  exact (geometric_sequence_of_equiv m (ContinuousMulEquiv.refl _) δ fun _ ↦ rfl).2

end FunctionField.RayClass
