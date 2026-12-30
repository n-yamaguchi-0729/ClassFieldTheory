/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTensorAction
public import Nyll.SchemeTheory.Nisnevich.MilnorPrepend

/-!
# Comparison of Milnor groups of fields with the graded quotient of the tensor algebra

Use left multiplication by degree-one classes to send a symbol to the
tensor quotient. For injectivity, let the quotient act on the graded product
of the groups presented by symbols, and evaluate at the empty symbol.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

variable (F : Type u) [Field F]

/-- Multiplication by degree-one elements in the tensor presentation. -/
def gradedMultiplication : SymbolOperators F (fun _ => MilnorKRing F) where
  act _ a := AddMonoidHom.mulLeft (milnorKSymbol F a)
  mul _ a b x := by
    change milnorKSymbol F (a * b) * x = _ * x + _ * x
    rw [milnorKSymbol_mul, add_mul]
  steinberg _ a b h x := by
    change milnorKSymbol F a * (milnorKSymbol F b * x) = 0
    rw [← mul_assoc, milnorKSymbol_mul_steinberg h, zero_mul]

/-- Interpret a symbol in the graded tensor presentation. -/
def toMilnorRing (n : ℕ) : K F n →+ MilnorKRing F :=
  (gradedMultiplication F).evaluate 1 n

private def gradedPrepend : SymbolOperators F (K F) where
  act _ := prepend
  mul _ := prepend_mul
  steinberg _ := prepend_steinberg

private def seed : ∀ n, K F n
  | 0 => symbol (fun _ => 1)
  | _ + 1 => 0

private def recover (n : ℕ) : MilnorKRing F →+ K F n where
  toFun x := (gradedPrepend F).ringAction x (seed F) n
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

variable {F} {n : ℕ}

theorem toMilnorRing_empty (a : Fin 0 → Fˣ) : toMilnorRing F 0 (symbol a) = 1 := by
  rw [toMilnorRing, SymbolOperators.evaluate_symbol, SymbolOperators.value]

theorem toMilnorRing_cons (a : Fˣ) (b : Fin n → Fˣ) :
    toMilnorRing F (n + 1) (symbol (Fin.cons a b)) =
      milnorKSymbol F a * toMilnorRing F n (symbol b) := by
  rw [toMilnorRing, toMilnorRing, SymbolOperators.evaluate_symbol,
    SymbolOperators.evaluate_symbol, SymbolOperators.value, Fin.cons_zero, Fin.tail_cons]
  rfl

theorem toMilnorRing_prepend (a : Fˣ) (b : K F n) :
    toMilnorRing F (n + 1) (prepend a b) = milnorKSymbol F a * toMilnorRing F n b := by
  have h : (toMilnorRing F (n + 1)).comp (prepend a) =
      (AddMonoidHom.mulLeft (milnorKSymbol F a)).comp (toMilnorRing F n) := by
    apply hom_ext
    intro c
    rw [AddMonoidHom.comp_apply, prepend_symbol, toMilnorRing_cons]
    rfl
  exact DFunLike.congr_fun h b

private theorem recover_symbol (a : Fin n → Fˣ) :
    recover F n (toMilnorRing F n (symbol a)) = symbol a := by
  induction n with
  | zero =>
    rw [toMilnorRing_empty]
    change (gradedPrepend F).ringAction 1 (seed F) 0 = _
    rw [map_one]
    exact congrArg symbol (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [← Fin.cons_self_tail a, toMilnorRing_cons]
    change (gradedPrepend F).ringAction _ (seed F) (n + 1) = _
    rw [SymbolOperators.ringAction_symbol_mul]
    change prepend (a 0) (recover F n (toMilnorRing F n (symbol (Fin.tail a)))) = _
    rw [ih, prepend_symbol]

theorem toMilnorRing_injective (F : Type u) [Field F] (n : ℕ) :
    Function.Injective (toMilnorRing F n) := by
  have h : (recover F n).comp (toMilnorRing F n) = AddMonoidHom.id _ :=
    hom_ext fun a => recover_symbol a
  exact Function.LeftInverse.injective (show Function.LeftInverse (recover F n)
    (toMilnorRing F n) from fun a => DFunLike.congr_fun h a)

theorem toMilnorRing_mem (a : K F n) : toMilnorRing F n a ∈ milnorKGrading F n := by
  have h : (QuotientAddGroup.mk' (milnorKGrading F n)).comp (toMilnorRing F n) = 0 := by
    apply hom_ext
    intro b
    rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    clear a
    induction n with
    | zero =>
      rw [toMilnorRing_empty]
      exact SetLike.one_mem_graded (A := milnorKGrading F)
    | succ n ih =>
      rw [← Fin.cons_self_tail b, toMilnorRing_cons]
      have ht := SetLike.mul_mem_graded (milnorKSymbol_mem_milnorKGrading (b 0)) (ih (Fin.tail b))
      rwa [add_comm 1 n] at ht
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun h a)

private theorem tensor_mem_range {t : MilnorKTensorAlgebra F}
    (ht : t ∈ milnorKTensorGrading F n) :
    (milnorKSteinbergIdeal F).ringCon.mk' t ∈ (toMilnorRing F n).range := by
  induction n generalizing t with
  | zero =>
    rw [milnorKTensorGrading, pow_zero, Submodule.one_eq_range] at ht
    obtain ⟨r, rfl⟩ := ht
    refine ⟨r • symbol (fun _ => 1), ?_⟩
    change _ = (milnorKSteinbergIdeal F).ringCon.mk'
      (algebraMap ℤ (MilnorKTensorAlgebra F) r)
    rw [map_zsmul, toMilnorRing_empty, Algebra.algebraMap_eq_smul_one, map_zsmul, map_one]
  | succ n ih =>
    rw [milnorKTensorGrading, pow_succ'] at ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨x, hx⟩ := ih hb
      refine ⟨prepend u.toMul x, ?_⟩
      rw [toMilnorRing_prepend, hx, map_mul]
      rfl
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

theorem range_toMilnorRing (F : Type u) [Field F] (n : ℕ) :
    (toMilnorRing F n).range = milnorKGrading F n := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact toMilnorRing_mem a
  · rintro _ ⟨t, ht, rfl⟩
    exact tensor_mem_range ht

/-- The natural identification with the homogeneous part of the Milnor K-ring. -/
def tensorEquiv (F : Type u) [Field F] (n : ℕ) : K F n ≃+ MilnorKTheory F n :=
  AddEquiv.ofBijective ((toMilnorRing F n).codRestrict (milnorKGrading F n) toMilnorRing_mem)
    ⟨fun _ _ h => toMilnorRing_injective F n (congrArg Subtype.val h), fun a => by
      obtain ⟨x, hx⟩ := (show a.val ∈ (toMilnorRing F n).range by
        rw [range_toMilnorRing]
        exact a.property)
      exact ⟨x, Subtype.ext hx⟩⟩

theorem tensorEquiv_val (a : K F n) : (tensorEquiv F n a).val = toMilnorRing F n a := rfl

end AlgebraicGeometry.RingMilnor
