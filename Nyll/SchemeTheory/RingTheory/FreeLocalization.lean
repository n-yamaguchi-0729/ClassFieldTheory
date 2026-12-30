/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.FreeEtale
public import Mathlib.RingTheory.RingHom.Smooth

/-! # Equivariant localization on the free locus -/

@[expose] public section

noncomputable section

universe u

namespace MulSemiringAction

variable {G R L : Type u} [Group G] [CommRing R] [Field L] [MulSemiringAction G R]
    [MulSemiringAction G L]

open IsLocalization

/-- The action on the distinguished open cut out by an invariant. -/
abbrev awayAction (d : R) (hd : ∀ g : G, g • d = d) :
    MulSemiringAction G (Localization.Away d) := by
  let S := Localization.Away d
  let i := algebraMap R S
  let f (g : G) := i.comp (toRingHom G R g)
  have hu (g : G) : IsUnit (f g d) := by
    change IsUnit (i (g • d))
    rw [hd]
    exact Away.algebraMap_isUnit _
  let a (g : G) : S →+* S := Away.lift d (hu g)
  have ha (g : G) (r : R) : a g (i r) = i (g • r) := Away.lift_eq d (hu g) r
  have hone : a 1 = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext r
    exact (ha 1 r).trans (congrArg i (one_smul G r))
  have hmul (g h : G) : a (g * h) = (a g).comp (a h) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext r
    change a (g * h) (i r) = a g (a h (i r))
    rw [ha, ha, ha, mul_smul]
  exact
    { smul := fun g b ↦ a g b
      one_smul := fun b ↦ DFunLike.congr_fun hone b
      mul_smul := fun g h b ↦ DFunLike.congr_fun (hmul g h) b
      smul_zero := fun g ↦ map_zero (a g)
      smul_add := fun g ↦ map_add (a g)
      smul_one := fun g ↦ map_one (a g)
      smul_mul := fun g ↦ map_mul (a g) }

theorem awayAction_map (d : R) (hd : ∀ g : G, g • d = d) (g : G) (r : R) :
    letI := awayAction d hd
    g • algebraMap R (Localization.Away d) r = algebraMap R (Localization.Away d) (g • r) := by
  let i := algebraMap R (Localization.Away d)
  have hu : IsUnit (i.comp (toRingHom G R g) d) := by
    change IsUnit (i (g • d))
    rw [hd]
    exact Away.algebraMap_isUnit _
  exact Away.lift_eq (S := Localization.Away d) d hu r

/-- A nonvanishing equivariant evaluation persists on the localization,
where differences dividing the denominator become units. -/
theorem exists_free_localization [IsDomain R]
    (d : R) (hd : ∀ g : G, g • d = d)
    (hf : ∀ g : G, g ≠ 1 → ∃ b : R, g • b - b ∣ d)
    (x : R →+* L) (hx : ∀ (g : G) r, x (g • r) = g • x r) (hn : x d ≠ 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : MulSemiringAction G S)
      (i : R →+* S) (b : S →+* L),
      i.Smooth ∧ Function.Injective i ∧ HasUnitDifferences G S ∧ b.comp i = x ∧
      (∀ (g : G) r, i (g • r) = g • i r) ∧ ∀ (g : G) s, b (g • s) = g • b s := by
  let S := Localization.Away d
  let := awayAction d hd
  let i := algebraMap R S
  let b : S →+* L := Away.lift d (isUnit_iff_ne_zero.mpr hn)
  have hb : b.comp i = x := Away.lift_comp d (isUnit_iff_ne_zero.mpr hn)
  have hd' : d ≠ 0 := by rintro rfl; simp only [map_zero, ne_eq, not_true_eq_false] at hn
  have hreg := powers_le_nonZeroDivisors_of_noZeroDivisors hd'
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hreg
  refine ⟨S, _, this, _, i, b, RingHom.Smooth.holdsForLocalizationAway S d,
    IsLocalization.injective S hreg, ?_, hb, fun g r ↦ (awayAction_map d hd g r).symm, ?_⟩
  · intro g hg
    obtain ⟨r, hr⟩ := hf g hg
    refine ⟨i r, ?_⟩
    rw [show g • i r = i (g • r) from awayAction_map d hd g r, ← map_sub]
    exact Away.isUnit_of_dvd d hr
  · intro g s
    have he : b.comp (toRingHom G S g) = (toRingHom G L g).comp b := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      ext r
      change b (g • i r) = g • b (i r)
      have hbi (a) : b (i a) = x a := DFunLike.congr_fun hb a
      rw [show g • i r = i (g • r) from awayAction_map d hd g r, hbi, hbi, hx]
    exact DFunLike.congr_fun he s

end MulSemiringAction
