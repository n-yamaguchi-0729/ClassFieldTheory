/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchFinite
public import Nyll.SchemeTheory.Nisnevich.PunctureBranchFiber

/-! # Bijection of normalized branches above a pointed étale neighbourhood

The sum over all prime divisors through the marked point and then
over the branches of each divisor is indexed by exactly the branches
of the original prime divisor, even if it is singular.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

open Puncture

variable (f : Y ⟶ X) (w : closedPoints Y) (x : closedPoints X)
    (hw : f w.val = x.val) (he : EtaleAt f w.val) (hi : IsIso (f.residueFieldMap w.val))
    (r : Branch x.val) (A : NormalizedComponent r.val)
    (B : ∀ q : {q : Branch w.val // f q.val = r.val}, NormalizedComponent q.val.val)

local notation "Q" => {q : Branch w.val // f q.val = r.val}
local notation "T" => Σ q : (Q), Fiber (B q) w

/-- The projection from all the upper normalized branches through the marked point. -/
def projectBranch (t : (T)) : A.Fiber x :=
  mapFiber f w x hw A (B t.1) t.1.property t.2

variable [IsLocallyNoetherian X]

include he hi in
theorem projectBranch_injective : Function.Injective (projectBranch f w x hw r A B) := by
  rintro ⟨a, t⟩ ⟨b, u⟩ h
  let s := mapFiber f w x hw A (B a) a.property t
  obtain ⟨c, hc⟩ := exists_covering_chart f w x hw he hi A s
  have hb : A.map (B b) f b.property u.val.val = s.val.val :=
    congrArg (fun v : A.Fiber x => v.val.val) h.symm
  have e : a = b := Subtype.ext (Subtype.ext
    ((c.point_eq hc (B a) a.property t.val.val t.property rfl).trans
      (c.point_eq hc (B b) b.property u.val.val u.property hb).symm))
  subst b
  have htu : t = u := Subtype.ext (Subtype.ext
    (c.unique hc (B a) a.property t.property rfl u.property hb))
  exact congrArg (Sigma.mk a) htu

include he hi in
theorem projectBranch_surjective : Function.Surjective (projectBranch f w x hw r A B) := by
  intro s
  obtain ⟨c, hc⟩ := exists_covering_chart f w x hw he hi A s
  have ht : coheight c.point = 1 :=
    (coheight_of_specializes f w he c.specializes).symm.trans
      ((congrArg coheight c.image).trans r.property.2)
  let a : (Q) := ⟨⟨c.point, c.specializes, ht⟩, c.image⟩
  obtain ⟨t, hy, hs⟩ := c.exists_over (B a)
  let v : (B a).Fiber w := ⟨⟨t, (B a).closed_of_inclusion w _ hy⟩, hy⟩
  exact ⟨⟨a, v⟩, Subtype.ext (Subtype.ext hs)⟩

/-- The étale branch correspondence, with no choice of local parameters. -/
def fiberEquiv : (T) ≃ A.Fiber x :=
  Equiv.ofBijective (projectBranch f w x hw r A B)
    ⟨projectBranch_injective f w x hw he hi r A B, projectBranch_surjective f w x hw he hi r A B⟩

theorem fiberEquiv_apply (q : (Q)) (t : (B q).Fiber w) :
    fiberEquiv f w x hw he hi r A B ⟨q, t⟩ = mapFiber f w x hw A (B q) q.property t := rfl

include he hi in
theorem finsum_mapFiber [IsFinite f] {C : Type v} [AddCommGroup C] (π : A.Fiber x → C) :
    (∑ᶠ q : (Q), ∑ᶠ t : (B q).Fiber w, π (mapFiber f w x hw A (B q) q.property t)) =
      ∑ᶠ s, π s := by
  classical
  have : Finite (Q) :=
    ((f.finite_preimage_singleton r.val).preimage
      (f := fun q : Branch w.val => q.val) Subtype.val_injective.injOn).to_subtype
  let := Fintype.ofFinite (Q)
  let : ∀ q : (Q), Fintype ((B q).Fiber w) := fun q => Fintype.ofFinite _
  rw [← finsum_comp_equiv (fiberEquiv f w x hw he hi r A B) (f := π)]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rfl

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
