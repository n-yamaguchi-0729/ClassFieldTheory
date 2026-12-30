/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenSection

/-! # Independence of regular-curve specialization

A map out of the curve summands which kills surface relations gives one
map out of the closed point. Only regular surface sections and symbols
lifted from the ambient ring are needed for the comparison.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open IsRegularLocalRing

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d n : ℕ}
    {G : Type*} [AddCommGroup G] {P Q : Ideal R}
    (i : ∀ P : Ideal R, RegularSection P 1 → K (ResidueField R) n →+ G)

/-- Compatibility on surface sections, tested on symbols consisting of
a parameter of the regular branch followed by lifted units. -/
def CompatibleOnSections : Prop :=
  ∀ (J : Ideal R) (hj : RegularSection J 2),
    letI := hj.1
    ∃ l : Residues (R ⧸ J) n →+ G, (∀ a, l (residues (R ⧸ J) n a) = 0) ∧
      ∀ (f : ParameterFlag (R ⧸ J)) (a : K R n),
        l (single f.branch n (flagTerm f (map (Ideal.Quotient.mk J) n a))) =
          i (flagIdeal J f) (regularSection_flagIdeal J f) (map (residue R) n a)

variable (hi : CompatibleOnSections i)

include hi in
theorem curveMap_eq_of_surface (h : OnRegularSurface P Q) :
    i P h.1 = i Q h.2.1 := by
  obtain ⟨hp, hq, J, hj, ip, iq⟩ := h
  let := hj.1
  obtain ⟨f, rfl⟩ := exists_flagIdeal hj hp ip
  obtain ⟨g, rfl⟩ := exists_flagIdeal hj hq iq
  obtain ⟨l, hl, hs⟩ := hi J hj
  let c : Classes (R ⧸ J) n →+ G := QuotientAddGroup.lift _ l (by
    rintro _ ⟨a, rfl⟩
    exact hl a)
  apply AddMonoidHom.ext
  intro b
  obtain ⟨a, rfl⟩ := map_surjective_of_localHom (residue R) residue_surjective n b
  rw [← hs f a, ← hs g a]
  have hd : ringKrullDim (R ⧸ J) = 2 := by rw [hj.2, Nat.cast_ofNat]
  have he := DFunLike.congr_fun (flagClass_eq f g hd n)
    (map (residue (R ⧸ J)) n (map (Ideal.Quotient.mk J) n a))
  rw [flagClass_of_map, flagClass_of_map] at he
  exact congrArg c he

include hi in
/-- In arbitrary dimension at least two, the comparison of curve maps
reduces to the surface relations on regular sections. -/
theorem curveMap_eq (hd : ringKrullDim R = ((d + 2 : ℕ) : WithBot ℕ∞))
    (hp : RegularSection P 1) (hq : RegularSection Q 1) : i P hp = i Q hq := by
  have h := regular_curve_chain hd hp hq
  induction h with
  | refl => rfl
  | tail _ h ih => exact (ih h.1).trans (curveMap_eq_of_surface i hi h)

end AlgebraicGeometry.RingMilnor.Surface.Gersten
