/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingHorizontal
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceLocal

/-! # Lifting a Milnor class on the section as a constant -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

open scoped nonZeroDivisors

variable {S : Type u} [CommRing S] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    (i : S →+* T) (hp : p.val.asIdeal.comap i = ⊥)

variable {E} (g : T →+* E) (hg : RingHom.ker g = p.val.asIdeal)
    (hs : ∀ a : S, g (i a) = algebraMap S E a)

include hg hs in
omit [IsNoetherianRing T] [IsDomain T] [IsDomain S] in
theorem comap_section : p.val.asIdeal.comap i = ⊥ := by
  rw [← hg, RingHom.comap_ker]
  have h : g.comp i = algebraMap S E := RingHom.ext hs
  rw [h, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]

include hg hs in
omit [IsNoetherianRing T] [IsDomain T] in
theorem surjective_residue_constant :
    Function.Surjective ((residue (At p)).comp (localConstant p E i hp)) := by
  have hu : p.val.asIdeal.primeCompl ≤ (IsUnit.submonoid E).comap g := by
    intro a ha
    exact isUnit_iff_ne_zero.mpr (fun he => ha (hg ▸ (show a ∈ RingHom.ker g from he)))
  let e : Kappa p →+* E := Ideal.ResidueField.lift p.val.asIdeal g hg.ge hu
  let c := (residue (At p)).comp (localConstant p E i hp)
  have h : e.comp c = RingHom.id E := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro a
    rw [RingHom.comp_apply, RingHom.id_apply]
    change e (residue (At p) (localConstant p E i hp (algebraMap S E a))) = _
    rw [localConstant_apply]
    have hr : residue (At p) (algebraMap T (At p) (i a)) = algebraMap T (Kappa p) (i a) :=
      (IsScalarTower.algebraMap_apply T (At p) (Kappa p) (i a)).symm
    rw [hr]
    exact (Ideal.ResidueField.lift_algebraMap p.val.asIdeal g hg.ge hu _).trans (hs a)
  exact fun z => ⟨e z, e.injective (DFunLike.congr_fun h (e z))⟩

variable (j : E →+* FractionRing T)
    (hj : ∀ a : S, j (algebraMap S E a) = algebraMap T (FractionRing T) (i a))

include hg hs hj in
/-- On a principal section every coefficient is the residue of one
equation times a class pulled from the function field of the base. -/
theorem exists_section_lift (hd : d ≠ 0) (h : Ideal.span {d} = p.val.asIdeal)
    (z : K (Kappa p) n) :
    ∃ a : K E n, divisorResidue p n (prepend (fractionUnit hd) (map j n a)) = z := by
  have hc := comap_section p i g hg hs
  obtain ⟨a, ha⟩ := map_surjective_of_localHom _
    (surjective_residue_constant p i hc g hg hs) n z
  exact ⟨a, (divisorResidue_section p i hc j hj hd h a).trans ha⟩

end AlgebraicGeometry.RingMilnor.Surface.Moving
