/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTensorEquiv
public import Nyll.SchemeTheory.Nisnevich.MilnorUnits
public import Nyll.SchemeTheory.Nisnevich.MilnorZero
public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.MilnorKTransport
public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.MilnorKSymbolProd
public import Mathlib.Data.List.OfFn

/-! # Naturality and low degrees of the tensor comparison -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

variable {F E : Type u} [Field F] [Field E] {n : ℕ}

theorem toMilnorRing_symbol (a : Fin n → Fˣ) :
    toMilnorRing F n (symbol a) = milnorKSymbolProd F (List.ofFn a) := by
  induction n with
  | zero =>
    rw [toMilnorRing_empty, List.ofFn_zero, milnorKSymbolProd_nil]
  | succ n ih =>
    rw [List.ofFn_succ, milnorKSymbolProd_cons, ← ih]
    exact (congrArg (fun b => toMilnorRing F (n + 1) (symbol b))
      (Fin.cons_self_tail a).symm).trans (toMilnorRing_cons _ _)

theorem toMilnorRing_map (f : F →+* E) (a : K F n) :
    toMilnorRing E n (map f n a) = milnorKRingMap f (toMilnorRing F n a) := by
  have h : (toMilnorRing E n).comp (map f n) =
      (milnorKRingMap f).toAddMonoidHom.comp (toMilnorRing F n) := by
    apply hom_ext
    intro b
    change toMilnorRing E n (map f n (symbol b)) = milnorKRingMap f (toMilnorRing F n (symbol b))
    rw [map_symbol, toMilnorRing_symbol, toMilnorRing_symbol, Function.comp_def,
      List.ofFn_comp' b (Units.map f.toMonoidHom)]
    induction List.ofFn b with
    | nil => rw [List.map_nil, milnorKSymbolProd_nil, milnorKSymbolProd_nil, map_one]
    | cons x xs ih =>
      rw [List.map_cons, milnorKSymbolProd_cons, milnorKSymbolProd_cons, ih, map_mul,
        milnorKSymbol_eq_mk', milnorKSymbol_eq_mk', milnorKRingMap_mk', milnorKTensorMap_ι,
        milnorKUnitsMap_ofMul]
      rfl
  exact DFunLike.congr_fun h a

theorem tensorEquiv_map (f : F →+* E) (a : K F n) :
    tensorEquiv E n (map f n a) = milnorKTransport f n (tensorEquiv F n a) :=
  Subtype.ext (toMilnorRing_map f a)

theorem toMilnorRing_zero_degree (a : K F 0) :
    toMilnorRing F 0 a = intEquiv F a • (1 : MilnorKRing F) := by
  obtain ⟨m, rfl⟩ := (intEquiv F).symm.surjective a
  rw [AddEquiv.apply_symm_apply]
  change toMilnorRing F 0 (m • symbol (fun _ => 1)) = _
  rw [map_zsmul, toMilnorRing_empty]

theorem toMilnorRing_units (a : Additive Fˣ) :
    toMilnorRing F 1 (ofUnits a) = milnorKSymbol F a.toMul := by
  change toMilnorRing F 1 (symbol (fun _ => a.toMul)) = _
  rw [toMilnorRing_symbol, List.ofFn_succ, List.ofFn_zero, milnorKSymbolProd_singleton]

theorem toMilnorRing_one_degree (a : K F 1) :
    toMilnorRing F 1 a = milnorKSymbol F (toUnits a).toMul :=
  (congrArg (toMilnorRing F 1) ((unitsEquiv F).symm_apply_apply a).symm).trans
    (toMilnorRing_units (toUnits a))

end AlgebraicGeometry.RingMilnor
