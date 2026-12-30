/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticAlgebraicClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Arithmetic fundamental group with simply connected geometric fibre -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] {Ω L : Type u} [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L]

/-- Injectivity of the induced map on fundamental groups is independent
of the chosen geometric point of a connected source. -/
theorem fundamentalGroupHom_injective_of_basePoint (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (x' : Spec (.of L) ⟶ X)
    (hi : Function.Injective (fundamentalGroupHom f x)) :
    Function.Injective (fundamentalGroupHom f x') := by
  let s := (nonempty_fiber_iso x' x).some
  intro a b h
  apply s.conjAut.injective
  apply hi
  rw [← fundamentalGroupHom_conjAut f x' x s, ← fundamentalGroupHom_conjAut f x' x s, h]

/-- Over any field, a trivial geometric fundamental group makes the
arithmetic fundamental group map bijective. -/
theorem fundamentalGroupHom_bijective_of_subsingleton_geometric
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)]
    (w : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)
    [Subsingleton π₁ᵉᵗ(w)] (x : Spec (.of L) ⟶ X) :
    Function.Bijective (fundamentalGroupHom f x) := by
  refine ⟨?_, fundamentalGroupHom_surjective_of_geometricallyConnected f x⟩
  apply fundamentalGroupHom_injective_of_basePoint f (w ≫ Limits.pullback.snd _ f)
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [fundamentalGroupHom_constantField_ker_eq_range_of_isAlgClosure k K X f w]
  apply eq_bot_iff.mpr
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a 1, map_one]
  exact Subgroup.one_mem _

end AlgebraicGeometry.FiniteEtale
