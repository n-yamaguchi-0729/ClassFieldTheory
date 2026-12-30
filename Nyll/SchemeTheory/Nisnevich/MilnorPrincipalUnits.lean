/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorUnits

/-! # Degree-one Milnor congruences and principal units

Both statements allow the unit ideal, when all integral units are allowed.
-/

public section

universe u

namespace AlgebraicGeometry.RingMilnor

variable {R : Type u} [CommRing R] (I : Ideal R)

theorem mem_congruence_one_iff (a : K R 1) :
    a ∈ congruence I 1 ↔ ((unitsEquiv R a).toMul : R) - 1 ∈ I := by
  constructor
  · intro ha
    apply (reduce_unit_eq_one_iff I _).mp
    have h := AddMonoidHom.mem_ker.mp (congruence_le_ker I 1 ha)
    have e := DFunLike.congr_fun (map_toUnits (Ideal.Quotient.mk I)) a
    rw [AddMonoidHom.comp_apply, h, map_zero] at e
    exact congrArg Additive.toMul e.symm
  intro h
  have ht := symbol_mem_congruence I (fun _ : Fin 1 => (unitsEquiv R a).toMul) 0 h
  change (unitsEquiv R).symm (unitsEquiv R a) ∈ congruence I 1 at ht
  rwa [AddEquiv.symm_apply_apply] at ht

variable (F : Type u) [Field F] [Algebra R F]

theorem mem_fractionCongruence_one_iff (a : K F 1) :
    a ∈ fractionCongruence F I 1 ↔ (unitsEquiv F a).toMul ∈ DVR.principal F I := by
  rw [DVR.mem_principal]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(unitsEquiv R b).toMul, (mem_congruence_one_iff I b).mp hb, ?_⟩
    exact congrArg (fun x : Additive Fˣ => (x.toMul : F))
      (DFunLike.congr_fun (map_toUnits (algebraMap R F)) b).symm
  rintro ⟨b, hb, he⟩
  refine ⟨symbol (fun _ => b), symbol_mem_congruence I _ 0 hb, ?_⟩
  apply (unitsEquiv F).injective
  change toUnits (map (algebraMap R F) 1 (symbol (fun _ => b))) = _
  rw [map_symbol, toUnits_symbol]
  exact Additive.toMul.injective (Units.ext he)

end AlgebraicGeometry.RingMilnor
