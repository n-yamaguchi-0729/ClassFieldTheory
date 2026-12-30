/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Classes
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Narrow
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Discrete interior divisors on arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

/-- Multiplicative notation for the free abelian group of the interior points. -/
def Divisors := Multiplicative (U →₀ ℤ)

instance : CommGroup (Divisors K U) := inferInstanceAs (CommGroup (Multiplicative (U →₀ ℤ)))
instance : TopologicalSpace (Divisors K U) := ⊥
instance : DiscreteTopology (Divisors K U) := ⟨rfl⟩
instance : IsTopologicalGroup (Divisors K U) := inferInstance

/-- Coordinates as a finitely supported integer vector. -/
def divisorEquiv : Divisors K U ≃* Multiplicative (U →₀ ℤ) := MulEquiv.refl _

/-- Restrict the normalized valuation vector of a finite idèle to the interior. -/
def divisor : FiniteIdeleGroup K →* Divisors K U :=
  (divisorEquiv K U).symm.toMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (M := ℤ)
      (Subtype.val_injective (p := fun v => v ∈ U))).toMultiplicative.comp
        FiniteIdeleGroup.valuationVector)

theorem divisor_apply (a : FiniteIdeleGroup K) (v : U) :
    (divisorEquiv K U (divisor K U a)).toAdd v =
      (FiniteIdeleGroup.localOrder v.val (a v.val)).toAdd :=
  FiniteIdeleGroup.valuationVector_apply a v.val

theorem divisor_eq_one_iff (a : FiniteIdeleGroup K) :
    divisor K U a = 1 ↔ ∀ v ∈ U, a v ∈ (v.adicCompletionIntegers K).units := by
  rw [← (divisorEquiv K U).injective.eq_iff, map_one, ← Multiplicative.toAdd.injective.eq_iff]
  constructor
  · intro he v hv
    rw [← FiniteIdeleGroup.localOrder_eq_zero_iff, ← divisor_apply K U a ⟨v, hv⟩, he]
    rfl
  · intro h
    ext v
    exact (divisor_apply K U a v).trans
      ((FiniteIdeleGroup.localOrder_eq_zero_iff _ _).mpr (h v.val v.property))

theorem continuous_divisor : Continuous (divisor K U) := by
  have ho := RayClass.isOpen_finiteCongruenceSubgroup (0 : RayClass.FiniteModulus K)
  rw [RayClass.finiteCongruenceSubgroup_zero] at ho
  apply ProCGroups.MonoidHom.continuous_of_isOpen_ker_to_discrete
  apply Subgroup.isOpen_mono _ ho
  exact fun a ha => (divisor_eq_one_iff K U a).mpr fun v _ => ha v

/-- A choice of finite idèle with the given interior divisor. -/
def divisorSection (a : Divisors K U) : FiniteIdeleGroup K :=
  FiniteIdeleGroup.valuationVectorSection
    ((divisorEquiv K U a).toAdd.mapDomain (fun v : U => v.val))

@[simp]
theorem divisor_divisorSection (a : Divisors K U) : divisor K U (divisorSection K U a) = a := by
  apply (divisorEquiv K U).injective
  apply Multiplicative.toAdd.injective
  ext v
  rw [divisor_apply, ← FiniteIdeleGroup.valuationVector_apply, divisorSection,
    FiniteIdeleGroup.valuationVector_valuationVectorSection]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
