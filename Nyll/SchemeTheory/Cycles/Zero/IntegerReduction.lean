/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.IntegerPrincipal
public import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
import Nyll.SchemeTheory.Sheaves.IdealSheafDataReducedSubschemeVanishingIdealLeKer
import Nyll.SchemeTheory.Cycles.Zero.Support

/-! # Invariance of arithmetic zero-cycles under thickenings -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry

variable {Y X : Scheme.{u}}

namespace ZeroCycle

/-- Zero-cycles have unique lifts to a surjective closed immersion. -/
theorem push_bijective_of_thickening [JacobsonSpace X] (i : Y ⟶ X)
    [IsClosedImmersion i] (hi : Function.Surjective i) : Function.Bijective (push i) := by
  have h (x : closedPoints X) : ∃ y : closedPoints Y, i.onClosedPoints y = x := by
    obtain ⟨y, hy⟩ := hi x.val
    have he : i ⁻¹' {x.val} = ({y} : Set Y) := by
      ext t
      change i t = x.val ↔ t = y
      rw [← hy, i.isClosedEmbedding.injective.eq_iff]
    have hc : IsClosed ({y} : Set Y) := he ▸ x.property.preimage i.continuous
    exact ⟨⟨y, hc⟩, Subtype.ext hy⟩
  choose g hg using h
  let r := lift fun x => point (g x)
  have he : r.comp (push i) = AddMonoidHom.id _ := by
    apply hom_ext
    intro y
    rw [AddMonoidHom.comp_apply, push_point, residueDegree_eq_one_of_isPreimmersion, one_smul,
      lift_point, AddMonoidHom.id_apply]
    exact congrArg point (Subtype.ext (i.isClosedEmbedding.injective
      (congrArg Subtype.val (hg (i.onClosedPoints y)))))
  exact ⟨Function.LeftInverse.injective (g := r) (fun a => DFunLike.congr_fun he a),
    fun a => exists_push_of_support_subset_range i a fun x _ => hi x.val⟩

end ZeroCycle

namespace IntegerChowZero

attribute [local instance] jacobsonSpace_spec_uliftInt

variable (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]

/-- Every principal relation on the thickening lifts from the reduced
curve itself. No pullback on Chow groups along a closed immersion is used. -/
theorem push_bijective_of_thickening (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : Function.Surjective i) : Function.Bijective (push (i ≫ p) p i rfl) := by
  have := p.arithmetic_jacobson
  have := (i ≫ p).arithmetic_jacobson
  have := QuasiCompact.compactSpace_of_compactSpace p
  let e := AddEquiv.ofBijective _ (ZeroCycle.push_bijective_of_thickening i hi)
  let φ := (classOf (i ≫ p)).comp e.symm.toAddMonoidHom
  have h (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
      (hd : schemeDeltaDimension integerChowSituation (V.subschemeι ≫ p) = ((1 : ℤ) : EInt))
      (g : (rationalFunctions V.subscheme)ˣ) :
      φ (ZeroCycle.ofCycle (principalDivisorPushforward integerChowSituation p V hV g)) = 0 := by
    have hv := (ZeroCycle.integer_delta_dimension_iff (V.subschemeι ≫ p) 1).mp hd
    have hl : i.ker ≤ V.subschemeι.ker :=
      Scheme.IdealSheafData.le_ker_of_range_subset_support _ _
        (fun y _ => i.range_subset_ker_support (hi y))
    let j := IsClosedImmersion.lift i V.subschemeι hl
    have hj : j ≫ i = V.subschemeι := IsClosedImmersion.lift_fac _ _ _
    have : IsClosedImmersion (j ≫ i) := hj.symm ▸ inferInstanceAs (IsClosedImmersion V.subschemeι)
    have := IsClosedImmersion.of_comp j i
    have he : (ZeroCycle.push i).comp (ZeroCycle.push j) = ZeroCycle.push V.subschemeι := by
      rw [← ZeroCycle.push_comp]
      congr 1
    have hf (d : ZeroCycle V.subscheme) :
        e.symm (ZeroCycle.push V.subschemeι d) = ZeroCycle.push j d :=
      e.symm_apply_eq.mpr (DFunLike.congr_fun he.symm d)
    let f := (rationalFunctionsEquivFunctionField V.subscheme).val
    have hn : f g.val ≠ 0 := (g.isUnit.map f).ne_zero
    rw [ZeroCycle.ofCycle_integerPrincipalPushforward p V hv g, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, hf, ← push_classOf (V.subschemeι ≫ p) (i ≫ p) j
        (specULiftZIsTerminal.hom_ext _ _)]
    exact (congrArg (push (V.subschemeι ≫ p) (i ≫ p) j (specULiftZIsTerminal.hom_ext _ _))
      (ZeroCycle.integerClassOf_principal (V.subschemeι ≫ p) hv hn)).trans (map_zero _)
  let ψ := ZeroCycle.descend integerChowSituation p φ h
  have hinv (a : IntegerChowZero (i ≫ p)) : ψ (push (i ≫ p) p i rfl a) = a := by
    obtain ⟨b, rfl⟩ := classOf_surjective (i ≫ p) a
    rw [push_classOf]
    have he := ZeroCycle.descend_toChow integerChowSituation integer_dimension_zero p φ h
      (ZeroCycle.push i b)
    exact he.trans (congrArg (classOf (i ≫ p)) (e.symm_apply_apply b))
  refine ⟨Function.LeftInverse.injective (g := ψ) hinv, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := classOf_surjective p a
  obtain ⟨c, hc⟩ := e.surjective b
  exact ⟨_, (push_classOf (i ≫ p) p i rfl c).trans (congrArg (classOf p) hc)⟩

/-- Canonical equivalence from the reduction, induced by its closed immersion. -/
def reductionEquiv : IntegerChowZero (X.reductionι ≫ p) ≃+ IntegerChowZero p :=
  AddEquiv.ofBijective _ (push_bijective_of_thickening p X.reductionι X.surjective_reductionι)

@[simp]
theorem reductionEquiv_classOf (a : ZeroCycle X.reduction) :
    let := p.arithmetic_jacobson
    reductionEquiv p (classOf (X.reductionι ≫ p) a) = classOf p (ZeroCycle.push X.reductionι a) :=
  push_classOf _ _ _ rfl a

end IntegerChowZero

end AlgebraicGeometry
