/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.BaseIndependence
public import Nyll.SchemeTheory.Cycles.Zero.Torsion

/-! # Finiteness of the degree-zero part under a change of ground field -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : X ⟶ Spec (.of K)) [IsProper q]

/-- If the degree-zero part is finite for one proper structure, it is
finite for any other. Positive multiple relations between closed points
are intrinsic and force all classes of degree zero to be torsion. -/
theorem finite_degree_ker_changeField [Finite (degree p).ker] :
    Finite (degree q).ker := by
  have ht : IsAddTorsion (degree q).ker := by
    apply isAddTorsion_degree_ker_of_points q
    intro x y
    obtain ⟨m, n, hm, hn, he⟩ := exists_point_multiples_of_finite p x y
    refine ⟨m, n, hm, hn, ?_⟩
    have h := congrArg (changeField p q) he
    rwa [map_nsmul, map_nsmul, changeField_classOf, changeField_classOf] at h
  have hz (a : (degree q).ker) : changeField q p a.val ∈ (degree p).ker := by
    obtain ⟨n, hn, he⟩ := (ht a).exists_nsmul_eq_zero
    have h : n • a.val = 0 := congrArg Subtype.val he
    have hd := congrArg ((degree p).comp (changeField q p)) h
    rw [map_nsmul, map_zero, nsmul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (Int.natCast_pos.mpr hn).ne'
  let j (a : (degree q).ker) : (degree p).ker := ⟨_, hz a⟩
  exact Finite.of_injective j fun _ _ h ↦
    Subtype.ext ((changeFieldEquiv q p).injective (congrArg Subtype.val h))

end AlgebraicGeometry.ChowZero
