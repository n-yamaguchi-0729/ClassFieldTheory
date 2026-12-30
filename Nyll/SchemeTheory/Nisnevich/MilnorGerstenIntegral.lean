/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenReduction
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceLocal

/-! # Integral classes supported on a single prime branch

On a branch cut out by a prime equation, any class from the local ring
of the branch is a single tame boundary. Lift its entries to the surface
and prepend the equation of the branch.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {n : ℕ}

section Normal

variable [IsIntegrallyClosed R]

local notation "F" => FractionRing R

attribute [local instance] dvr

theorem residues_prepend_mapped_symbol {x : R} (hx : Prime x) (a : Fin (n + 1) → Rˣ) :
    residues R n (prepend (fractionUnit hx.ne_zero) (map (algebraMap R F) (n + 1) (symbol a))) =
      single (primeDivisor hx) n (map (algebraMap R (Kappa (primeDivisor hx))) (n + 1)
        (symbol a)) := by
  let u (p : HeightOnePrime R) := Units.map (algebraMap R (At p)).toMonoidHom ∘ a
  have hu (p : HeightOnePrime R) :
      DVR.unitInField (At p) F ∘ u p = Units.map (algebraMap R F).toMonoidHom ∘ a :=
    funext fun i => Units.ext (IsScalarTower.algebraMap_apply R (At p) F (a i : R)).symm
  rw [map_symbol, map_symbol, prepend_symbol]
  apply DFinsupp.ext
  intro p
  by_cases e : primeDivisor hx = p
  · subst p
    rw [single_apply, ← hu (primeDivisor hx), ← uniformizer_eq_fractionUnit hx]
    refine (tameResidue_uniformizer F (primeDivisor_uniformizer hx)
      (u (primeDivisor hx))).trans (congrArg symbol ?_)
    exact funext fun i => Units.ext
      (IsScalarTower.algebraMap_apply R (At (primeDivisor hx))
        (Kappa (primeDivisor hx)) (a i : R)).symm
  · obtain ⟨v, hv, _⟩ := local_fractionUnit p hx.ne_zero ((primeDivisor_ne_iff hx _).mp e)
    rw [single_apply_ne e, ← hu p, ← hv, ← Fin.comp_cons]
    exact tameResidue_units (At p) F (Fin.cons v (u p))

theorem residues_prepend_mapped {x : R} (hx : Prime x) (z : K R (n + 1)) :
    residues R n (prepend (fractionUnit hx.ne_zero) (map (algebraMap R F) (n + 1) z)) =
      single (primeDivisor hx) n (map (algebraMap R (Kappa (primeDivisor hx))) (n + 1) z) := by
  have e : (residues R n).comp ((prepend (fractionUnit hx.ne_zero)).comp
      (map (algebraMap R F) (n + 1))) =
      (single (primeDivisor hx) n).comp (map (algebraMap R (Kappa (primeDivisor hx))) (n + 1)) :=
    hom_ext fun a => residues_prepend_mapped_symbol hx a
  exact DFunLike.congr_fun e z

end Normal

theorem single_map_mem_range [UniqueFactorizationMonoid R] [IsLocalRing R]
    (p : HeightOnePrime R) (z : K (R ⧸ p.val.asIdeal) (n + 1)) :
    single p n (map (algebraMap (R ⧸ p.val.asIdeal) (Kappa p)) (n + 1) z) ∈
      (residues R n).range := by
  obtain ⟨a, rfl⟩ := map_quotient_surjective p.val.asIdeal (n + 1) z
  obtain ⟨x, hx, rfl⟩ := exists_primeDivisor p
  refine ⟨_, (residues_prepend_mapped hx a).trans (congrArg (single (primeDivisor hx) n) ?_)⟩
  rw [← AddMonoidHom.comp_apply, ← map_comp]
  rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten
