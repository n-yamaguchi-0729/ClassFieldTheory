/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenExact
public import Nyll.SchemeTheory.Nisnevich.MilnorPrependNaturality

/-! # Explicit representatives of a flag class in every weight -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor

namespace Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (f : ParameterFlag R) {n : ℕ}

local notation "F" => FractionRing R

/-- A rational symbol with the flag parameters in the first two slots. -/
def flagPair (z : K R n) : K F (n + 2) :=
  prepend (fractionUnit f.ht.ne_zero)
    (prepend (fractionUnit (show f.s ≠ 0 from fun h => f.s_notMem (h ▸ Ideal.zero_mem _)))
      (map (algebraMap R F) n z))

/-- The second parameter followed by the restriction of a class on the surface. -/
def flagTerm (z : K R n) : K (Kappa f.branch) (n + 1) :=
  prepend (germ f.branch f.s f.s_notMem).toMul
    (map (algebraMap R (Kappa f.branch)) n z)

attribute [local instance] dvr

theorem residueAt_flagPair [IsIntegrallyClosed R] (z : K R n) :
    residueAt f.branch n (flagPair f z) = flagTerm f z := by
  have hs : f.s ≠ 0 := fun h => f.s_notMem (h ▸ Ideal.zero_mem _)
  obtain ⟨v, hv, he⟩ := local_fractionUnit f.branch hs f.s_notMem
  let a := map (algebraMap R (At f.branch)) n z
  have h₁ : map (algebraMap (At f.branch) F) (n + 1) (prepend v a) =
      prepend (fractionUnit hs) (map (algebraMap R F) n z) := by
    rw [map_prepend, IsScalarTower.algebraMap_eq R (At f.branch) F, map_comp]
    exact congrArg (fun x => prepend x _) hv
  have h₂ : map (residue (At f.branch)) (n + 1) (prepend v a) = flagTerm f z := by
    rw [map_prepend, flagTerm, IsScalarTower.algebraMap_eq R (At f.branch) (Kappa f.branch),
      map_comp]
    exact congrArg (fun x => prepend x (map (residue (At f.branch)) n a))
      (congrArg Additive.toMul he)
  rw [flagPair, ← h₁, ← uniformizer_eq_fractionUnit f.ht]
  exact (tameResidue_uniformizer_map F (primeDivisor_uniformizer f.ht) _).trans h₂

variable [IsLocalRing R]

theorem regularBoundary_flagTerm (z : K R n) :
    regularBoundary f n (flagTerm f z) = map (residue R) n z := by
  let S := R ⧸ f.branch.val.asIdeal
  let : IsDiscreteValuationRing S := f.dvr
  let π := Ideal.Quotient.mk f.branch.val.asIdeal
  let e := (branchResidueEquiv f.branch).symm.toRingHom
  have h₁ : flagTerm f z = prepend (DVR.uniformizer (Kappa f.branch) f.hs)
      (map (algebraMap S (Kappa f.branch)) n (map π n z)) := by
    rw [← AddMonoidHom.comp_apply (map _ n), ← map_comp]
    rfl
  have h₂ : e.comp ((residue S).comp π) = residue R :=
    RingHom.ext fun r => (branchResidueEquiv f.branch).symm_apply_apply (residue R r)
  rw [regularBoundary, AddMonoidHom.comp_apply, h₁, tameResidue_uniformizer_map,
    ← h₂, map_comp, map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]

theorem flagClass_of_map [UniqueFactorizationMonoid R] (z : K R n) :
    flagClass f n (map (residue R) n z) =
      QuotientAddGroup.mk (single f.branch n (flagTerm f z)) := by
  rw [← regularBoundary_flagTerm f z, flagClass_regularBoundary]

end Surface.Gersten

end AlgebraicGeometry.RingMilnor
