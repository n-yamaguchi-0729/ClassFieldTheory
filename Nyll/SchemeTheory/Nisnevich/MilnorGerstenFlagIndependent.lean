/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlagSwap
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag

/-! # Independence of the regular flag in every weight

In the DVR cut out by the first parameter of the second flag, one of the
parameters of the first flag still generates the maximal ideal. Thus at most
two exchanges suffice, even over a residue field with two elements.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (f g : ParameterFlag R)

private theorem transverse_or :
    maximalIdeal R = Ideal.span {f.t} ⊔ Ideal.span {g.t} ∨
      maximalIdeal R = Ideal.span {f.s} ⊔ Ideal.span {g.t} := by
  let P := g.branch.val.asIdeal
  let m := Ideal.Quotient.mk P
  have hm : Function.Surjective m := Ideal.Quotient.mk_surjective
  let : IsDiscreteValuationRing (R ⧸ P) := g.dvr
  have hP : P ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr g.ht.not_isUnit
  have he : (maximalIdeal R).map m = (Ideal.span {f.s}).map m ⊔ (Ideal.span {f.t}).map m := by
    rw [f.maximalIdeal_eq, Ideal.map_sup]
  have hf (a : R) (h : (maximalIdeal R).map m = (Ideal.span {a}).map m) :
      maximalIdeal R = Ideal.span {a} ⊔ Ideal.span {g.t} := by
    have e := congrArg (Ideal.comap m) h
    rw [Ideal.comap_map_of_surjective m hm, Ideal.comap_map_of_surjective m hm,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hP] at e
    exact e
  rcases (ValuationRing.le_total_ideal (R ⧸ P)).total
      ((Ideal.span {f.s}).map m) ((Ideal.span {f.t}).map m) with h | h
  · exact Or.inl (hf _ (he.trans (sup_of_le_right h)))
  · exact Or.inr (hf _ (he.trans (sup_of_le_left h)))

variable [UniqueFactorizationMonoid R] (hd : ringKrullDim R = 2) (n : ℕ)

include hd in
private theorem flagClass_transverse (h : maximalIdeal R = Ideal.span {f.t} ⊔ Ideal.span {g.t}) :
    flagClass f n = flagClass g n := by
  let u := ParameterFlag.ofPair hd f.t g.t (h.trans (sup_comm _ _))
  let v := ParameterFlag.ofPair hd g.t f.t h
  exact (flagClass_eq_of_t_eq f u rfl n).trans
    ((flagClass_swap u v rfl rfl n).trans (flagClass_eq_of_t_eq v g rfl n))

include hd in
/-- The surjective flag map is canonical, independently of the existence
of a second differential on the Gersten complex. -/
theorem flagClass_eq : flagClass f n = flagClass g n := by
  rcases transverse_or f g with h | h
  · exact flagClass_transverse f g hd n h
  let u := ParameterFlag.ofPair hd f.s f.t (f.maximalIdeal_eq.trans (sup_comm _ _))
  exact (flagClass_swap f u rfl rfl n).trans (flagClass_transverse u g hd n h)

end AlgebraicGeometry.RingMilnor.Surface.Gersten
