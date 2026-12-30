/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Reciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassDensity
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ProfiniteDegree
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Degree
public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeCokernel
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The point characterization and degree of geometric reciprocity -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (z : Spec (.of L) ⟶ X)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- Kerz–Schmidt, §7. The values on closed points determine the
continuous reciprocity homomorphism uniquely. -/
theorem existsUnique_reciprocity :
    ∃! ρ : Classes p →+ B, Continuous ρ ∧ ∀ x : closedPoints X,
      let := p.finite_residueField_of_closed x
      ρ (cycles p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) := by
  refine ⟨reciprocity p z, ⟨continuous_reciprocity p z, reciprocity_point p z⟩, ?_⟩
  rintro ρ ⟨hc, he⟩
  have : T2Space B := (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  exact continuous_hom_ext p hc (continuous_reciprocity p z)
    fun x ↦ (he x).trans (reciprocity_point p z x).symm

/-- Degree compatibility extends from a dense group of zero-cycles. -/
theorem degree_of_dense_cycles {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (u : ZeroCycle X →+ A) (hu : DenseRange u)
    (d : A →+ ℤ) (hd : Continuous d) (he : d.comp u = ZeroCycle.degree p)
    (φ : A →+ B) (hc : Continuous φ) (hφ : φ.comp u = artin p z) (a : A) :
    (profiniteDegree p z (φ a).toMul).toAdd = (d a : ZHat) := by
  let f (x : A) := (profiniteDegree p z (φ x).toMul).toAdd
  let g (x : A) := (d x : ZHat)
  have hf : Continuous f :=
    continuous_toAdd.comp ((profiniteDegree p z).continuous.comp (continuous_toMul.comp hc))
  have hg : Continuous g := (continuous_of_discreteTopology (f := (Int.cast : ℤ → ZHat))).comp hd
  refine congr_fun (hu.equalizer hf hg ?_) a
  funext y
  change (profiniteDegree p z (φ.comp u y).toMul).toAdd = (d.comp u y : ZHat)
  rw [he, hφ]
  let := Fintype.ofFinite k
  exact (profiniteDegree_eq_intCast p z _ _).mpr (artin_degree p z (AlgebraicClosure k) y)

/-- On the full Wiesend group, arithmetic degree really takes its
values in the image of the integers. -/
theorem profiniteDegree_reciprocity (a : Classes p) :
    (profiniteDegree p z (reciprocity p z a).toMul).toAdd = (degree p a : ZHat) :=
  degree_of_dense_cycles p z (cycles p) (cycles_dense p) (degree p) (continuous_degree p)
    (AddMonoidHom.ext (degree_cycles p)) (reciprocity p z) (continuous_reciprocity p z)
    (AddMonoidHom.ext (reciprocity_cycles p z)) a

theorem reciprocity_ker_le_degree_ker : (reciprocity p z).ker ≤ (degree p).ker := by
  intro x hx
  apply AddMonoidHom.mem_ker.mpr
  apply zHat_intCast_injective
  rw [← profiniteDegree_reciprocity p z, AddMonoidHom.mem_ker.mp hx, toMul_zero, map_one,
    toAdd_one, Int.cast_zero]

/-- The connected component is invisible to every profinite target. -/
theorem component_le_reciprocity_ker :
    AddSubgroup.connectedComponentOfZero (Classes p) ≤ (reciprocity p z).ker := by
  intro x hx
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have he := (continuous_reciprocity p z).mapsTo_connectedComponent 0 hx
  rw [map_zero, connectedComponent_eq_singleton, Set.mem_singleton_iff] at he
  exact he

end HigherDimensionalClassFieldTheory.Wiesend
