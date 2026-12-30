/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Degree
public import Nyll.SchemeTheory.Cycles.Zero.PositiveDegree
public import Nyll.GaloisCohomology.ProfiniteIntegers.IntegralFiber
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Integral fibres of the reciprocity image -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

variable [Finite (ChowZero.degree p).ker]

/-- If degree zero is finite, taking the closure adds no points of integral
degree. The degree in this statement is relative to the original base field. -/
theorem exists_reciprocity_of_mem_closure {g : G} (hg : g ∈ closure (Set.range ρ)) (n : ℤ)
    (hn : abelianArithmetic k κ p z g = frobeniusPowers k (Multiplicative.ofAdd n)) :
    ∃ a : ChowZero p, ChowZero.degree p a = n ∧ (reciprocity p z a).toMul = g := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have : Finite (d).ker := inferInstanceAs (Finite (ChowZero.degree p).ker)
  obtain ⟨t, ht⟩ := ChowZero.exists_positive_degree p
  obtain ⟨a, ha, he⟩ := integral_degree_fiber d ρ (profiniteDegree p z)
    (fun a ↦ profiniteDegree_reciprocity p z a.toAdd) (t := Multiplicative.ofAdd t)
    ht hg n ((profiniteDegree_eq_intCast p z g n).mpr hn)
  exact ⟨a.toAdd, ha, he⟩

/-- With density the arithmetic test alone characterizes the image of a
specified degree, for positive and negative integers alike. -/
theorem exists_reciprocity_iff (hd : DenseRange ρ) (g : G) (n : ℤ) :
    (∃ a : ChowZero p, ChowZero.degree p a = n ∧ (reciprocity p z a).toMul = g) ↔
      abelianArithmetic k κ p z g = frobeniusPowers k (Multiplicative.ofAdd n) := by
  refine ⟨?_, exists_reciprocity_of_mem_closure p z (hd g) n⟩
  rintro ⟨a, rfl, rfl⟩
  exact (profiniteDegree_eq_intCast p z _ _).mp (profiniteDegree_reciprocity p z a)

/-- The reciprocity image consists exactly of the arithmetic integer powers. -/
theorem mem_reciprocity_range_iff (hd : DenseRange ρ) (g : G) :
    g ∈ (ρ).range ↔ abelianArithmetic k κ p z g ∈ (frobeniusPowers k).range := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨d a, ((exists_reciprocity_iff p z hd (ρ a) (d a).toAdd).mp
      ⟨a.toAdd, rfl, rfl⟩).symm⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, _, ha⟩ := (exists_reciprocity_iff p z hd g n.toAdd).mpr hn.symm
    exact ⟨Multiplicative.ofAdd a, ha⟩

end HigherDimensionalClassFieldTheory
