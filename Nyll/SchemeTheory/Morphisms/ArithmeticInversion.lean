/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat

/-! # Inverting an integer on an affine arithmetic open -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {S : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [IsDominant r]

include r in
theorem Scheme.Hom.exists_affine_inverting {n : ℕ} (hn : n ≠ 0) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      IsUnit (n : Γ(U.toScheme, ⊤)) := by
  have : CharZero (IsLocalRing.ResidueField (S.presheaf.stalk (genericPoint S))) :=
    r.arithmetic_generic_charZero
  let t := (n : Γ(S, ⊤))
  have hx : genericPoint S ∈ S.basicOpen t := by
    rw [Scheme.mem_basicOpen_top]
    apply isUnit_of_map_unit (IsLocalRing.residue _) _
    rw [show S.presheaf.germ ⊤ (genericPoint S) trivial t = (n : S.presheaf.stalk _) from
      map_natCast (S.presheaf.germ ⊤ (genericPoint S) trivial).hom n, map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  obtain ⟨U, hu, hm, h⟩ := exists_isAffineOpen_mem_and_subset hx
  have he : ⊤ ≤ U.ι ⁻¹ᵁ S.basicOpen t := fun x _ => h x.property
  have ht : IsUnit (n : Γ(S, S.basicOpen t)) := by
    have hl := S.toRingedSpace.isUnit_res_basicOpen t
    exact (map_natCast (S.presheaf.map (homOfLE (S.basicOpen_le t)).op).hom n) ▸ hl
  refine ⟨U, hm, hu, ?_⟩
  simpa only [map_natCast] using ht.map (U.ι.appLE _ ⊤ he).hom

end AlgebraicGeometry
