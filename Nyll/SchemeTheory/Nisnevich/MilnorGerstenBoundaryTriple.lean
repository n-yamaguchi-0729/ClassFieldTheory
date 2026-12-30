/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenTameTriple

/-! # Cyclic reciprocity of three distinct prime divisors -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {x y z : R} (hx : Prime x) (hy : Prime y) (hz : Prime z)

theorem not_dvd_of_divisor_ne (e : primeDivisor hx ≠ primeDivisor hy) : ¬x ∣ y :=
  Ideal.mem_span_singleton.not.mp ((primeDivisor_ne_iff hy _).mp e.symm)

variable [IsLocalRing R] (hdim : ringKrullDim R = 2)

include hdim in
private theorem exists_intersection (e : primeDivisor hx ≠ primeDivisor hy) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Nonempty (Det.Slice x y M) := by
  let p := primeDivisor hx
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  exact exists_slice_of_divisor hdim p (primeDivisor_asIdeal hx)
    ((primeDivisor_ne_iff hy p).mp e.symm)

/-- The residue on the first divisor of the triple of prime functions. -/
def pairOfGerms (hxy : primeDivisor hx ≠ primeDivisor hy)
    (hxz : primeDivisor hx ≠ primeDivisor hz) : K (Kappa (primeDivisor hx)) 2 :=
  fieldPair (germ (primeDivisor hx) y ((primeDivisor_ne_iff hy _).mp hxy.symm)).toMul
    (germ (primeDivisor hx) z ((primeDivisor_ne_iff hz _).mp hxz.symm)).toMul

variable [IsNagataRing R]

theorem intersectionSymbol_pairOfGerms (hxy : primeDivisor hx ≠ primeDivisor hy)
    (hxz : primeDivisor hx ≠ primeDivisor hz) :
    Det.IsIntersectionSymbol x z y (toUnits
      (boundaryAt hdim (primeDivisor hx) 1 (pairOfGerms hx hy hz hxy hxz))).toMul := by
  let p := primeDivisor hx
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  exact intersectionSymbol_boundaryAt hdim p (primeDivisor_asIdeal hx)
    ((primeDivisor_ne_iff hz p).mp hxz.symm) ((primeDivisor_ne_iff hy p).mp hxy.symm)

/-- The three local contributions cancel. The tame determinant reverses the pair. -/
theorem boundaryAt_pairOfGerms_cyclic (hxy : primeDivisor hx ≠ primeDivisor hy)
    (hxz : primeDivisor hx ≠ primeDivisor hz) (hyz : primeDivisor hy ≠ primeDivisor hz) :
    boundaryAt hdim (primeDivisor hx) 1 (pairOfGerms hx hy hz hxy hxz) +
    boundaryAt hdim (primeDivisor hy) 1 (pairOfGerms hy hz hx hyz hxy.symm) +
    boundaryAt hdim (primeDivisor hz) 1 (pairOfGerms hz hx hy hxz.symm hyz.symm) = 0 := by
  obtain ⟨M, _, _, ⟨X⟩⟩ := exists_intersection hz hy hdim hyz.symm
  obtain ⟨N, _, _, ⟨Y⟩⟩ := exists_intersection hy hx hdim hxy.symm
  obtain ⟨P, _, _, ⟨Z⟩⟩ := exists_intersection hx hz hdim hxz
  have d := Det.cyclic X Y Z hx hz hy
    (not_dvd_of_divisor_ne hx hz hxz) (not_dvd_of_divisor_ne hx hy hxy)
    (not_dvd_of_divisor_ne hz hx hxz.symm) (not_dvd_of_divisor_ne hz hy hyz.symm)
    (not_dvd_of_divisor_ne hy hx hxy.symm) (not_dvd_of_divisor_ne hy hz hyz)
    (intersectionSymbol_pairOfGerms hx hy hz hdim hxy hxz)
    (intersectionSymbol_pairOfGerms hz hx hy hdim hxz.symm hyz.symm)
    (intersectionSymbol_pairOfGerms hy hz hx hdim hyz hxy.symm)
  apply (unitsEquiv (ResidueField R)).injective
  rw [add_right_comm, map_add, map_add, map_zero]
  exact Additive.toMul.injective d

end AlgebraicGeometry.RingMilnor.Surface.Gersten
