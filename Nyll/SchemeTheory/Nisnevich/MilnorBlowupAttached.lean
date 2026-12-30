/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupTangent

/-! # Branches characterized by local birational specialization -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- A local curve and a point on its normalization over the closed point. -/
abbrev Branches (A : Type u) [CommRing A] := Σ p : HeightOnePrime A, Vals p

/-- A specialization defined by the branch associated to a rank-one valuation. -/
def Attached {A : Type u} [CommRing A] {V : Type u} [CommRing V] (f : A →+* V)
    (b : Branches A) : Prop :=
  ∃ e : ValRing b.1 b.2 ≃+* V, ∀ r, e (toVal b.1 b.2 r) = f r

variable {V : Type u} [CommRing V] {f : R →+* V} {b : Branches R}

omit [IsDomain R] [IsNoetherianRing R] in
theorem Attached.ker (h : Attached f b) : b.1.val.asIdeal = f.ker := by
  obtain ⟨e, he⟩ := h
  refine Ideal.ext fun r => ?_
  rw [← toVal_ker b.1 b.2, RingHom.mem_ker, RingHom.mem_ker, ← he,
    map_eq_zero_iff _ e.injective]

variable [IsLocalRing R] (hd : ringKrullDim R = 2)
    [IsDomain V] [IsDiscreteValuationRing V] (f : R →+* V) [IsLocalHom f]

include hd in
omit [IsDomain R] in
theorem exists_unique_attached (hk : f.ker.height = 1) (hc : Clears f ⊥) :
    ∃! b : Branches R, Attached f b := by
  let p : HeightOnePrime R := ⟨⟨f.ker, RingHom.ker_isPrime f⟩, hk⟩
  obtain ⟨v, hv, hu⟩ := exists_unique_branch p hd f rfl hc
  refine ⟨⟨p, v⟩, hv, ?_⟩
  rintro ⟨q, w⟩ hw
  obtain rfl : q = p := Subtype.ext (PrimeSpectrum.ext (Attached.ker hw))
  exact congrArg (Sigma.mk p) (hu w hw)

variable {S : Type u} [CommRing S]

omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] in
theorem Clears.comp {g : R →+* S} {W : Type u} [CommRing W] [IsDomain W] {j : S →+* W}
    (hg : Clears g j.ker) (hj : Clears j ⊥) : Clears (j.comp g) ⊥ := by
  intro b
  obtain ⟨c, d, hd, e⟩ := hj b
  obtain ⟨x, y, hy, hx⟩ := hg c
  obtain ⟨r, s, hs, hr⟩ := hg d
  change j d ≠ 0 at hd
  refine ⟨s * x, y * r, ?_, ?_⟩
  · change j (g (y * r)) ≠ 0
    rw [map_mul, ← hr, map_mul, map_mul]
    exact mul_ne_zero hy (mul_ne_zero hs hd)
  · simp only [RingHom.comp_apply, map_mul, ← hr, ← hx]
    rw [← e]
    ac_rfl

/-- The normalized branches correspond via a map that is birational on their curves. -/
def Matches {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (b : Branches A) (c : Branches B) : Prop :=
  Attached (V := ValRing c.1 c.2) ((toVal c.1 c.2).comp g) b

omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] in
theorem Matches.comap {g : R →+* S} {c : Branches S} (h : Matches g b c) :
    b.1.val.asIdeal = c.1.val.asIdeal.comap g := by
  obtain ⟨e, he⟩ := h
  refine Ideal.ext fun r => ?_
  rw [← toVal_ker b.1 b.2, ← toVal_ker c.1 c.2, Ideal.mem_comap, RingHom.mem_ker,
    RingHom.mem_ker, ← RingHom.comp_apply, ← he, map_eq_zero_iff _ e.injective]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
