/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsLocal

/-! # Local divisors with modulus on a function field

At each place, keep a rational function up to multiplication by a
unit congruent to one. The finitely supported families form the divisor
group. The principal relations are the images of global functions.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve Filter

namespace FunctionField.RayClass

/-- Finitely supported families of local classes, written multiplicatively. -/
def divisorSum {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)] :
    Subgroup (∀ i, A i) where
  carrier := {a | ∀ᶠ i in cofinite, a i = 1}
  one_mem' := by
    change ∀ᶠ i in cofinite, (1 : A i) = 1
    exact Eventually.of_forall fun _ => rfl
  mul_mem' {a b} ha hb := by
    change ∀ᶠ i in cofinite, a i * b i = 1
    filter_upwards [ha, hb] with i hi hj
    rw [hi, hj, one_mul]
  inv_mem' {a} ha := by
    change ∀ᶠ i in cofinite, (a i)⁻¹ = 1
    filter_upwards [ha] with i hi
    rw [hi, inv_one]

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (m : Modulus k K)

local notation "A" v:max => Kˣ ⧸ congruenceAt m v

/-- The direct sum of rational divisor groups with the given modulus. -/
def modulusDivisors : Subgroup (∀ v : Place k K, A v) :=
  divisorSum fun v : Place k K => A v

theorem mem_modulusDivisors (a : ∀ v : Place k K, A v) :
    a ∈ modulusDivisors m ↔ {v | a v ≠ 1}.Finite := Iff.rfl

/-- Evaluation at a place. -/
def modulusAt (v : Place k K) : modulusDivisors m →* A v where
  toFun a := a.val v
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- Inclusion of a single local factor. -/
def modulusPoint (v : Place k K) : A v →* modulusDivisors m where
  toFun x := ⟨Pi.mulSingle v x, (eventually_cofinite_ne v).mono fun _ h =>
    Pi.mulSingle_eq_of_ne (M := fun u : Place k K => A u) h x⟩
  map_one' := Subtype.ext (Pi.mulSingle_one v)
  map_mul' x y := Subtype.ext (Pi.mulSingle_mul (f := fun u : Place k K => A u) v x y)

@[simp]
theorem modulusAt_point (v : Place k K) (x : A v) :
    modulusAt m v (modulusPoint m v x) = x := by
  classical
  exact Pi.mulSingle_eq_same (M := fun u : Place k K => A u) v x

theorem modulusAt_point_of_ne {v w : Place k K} (h : w ≠ v) (x : A v) :
    modulusAt m w (modulusPoint m v x) = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne (M := fun u : Place k K => A u) h x

/-- A divisor is the product of its local classes over any finite set
containing its support. -/
theorem prod_modulusPoint_eq (a : modulusDivisors m) (s : Finset (Place k K))
    (hs : ∀ v ∉ s, a.val v = 1) :
    ∏ v ∈ s, modulusPoint m v (a.val v) = a := by
  classical
  apply Subtype.ext
  funext w
  change modulusAt m w _ = a.val w
  rw [map_prod, Finset.prod_eq_single w, modulusAt_point]
  · intro v _ hv
    exact modulusAt_point_of_ne m (Ne.symm hv) _
  · intro hw
    rw [modulusAt_point, hs w hw]

/-- Commutativity of local divisor classes gives normality of the
principal image and all other divisor subgroups. -/
instance modulusDivisors_isMulCommutative : IsMulCommutative (modulusDivisors m) :=
  IsMulCommutative.of_comm fun a b => mul_comm a b

variable [HasPrincipalDivisors k K]

theorem finite_notMem_congruenceAt (x : Kˣ) : {v | x ∉ congruenceAt m v}.Finite := by
  change ∀ᶠ v in cofinite, x ∈ congruenceAt m v
  let a := IdeleGroup.principalIdele k K x
  filter_upwards [IdeleGroup.eventually_mem_localUnits a, m.support.eventually_cofinite_notMem]
    with v hv hm
  change a v ∈ localHigherUnitGroup v (m v)
  rw [Finsupp.notMem_support_iff.mp hm, localHigherUnitGroup_zero]
  exact hv

/-- The principal divisor with modulus, keeping the unit classes at
every place in the support of the modulus. -/
def diag : Kˣ →* modulusDivisors m where
  toFun x := ⟨fun v => QuotientGroup.mk x, by
    apply (mem_modulusDivisors m _).mpr
    refine (finite_notMem_congruenceAt m x).subset ?_
    exact fun v hv h => hv ((QuotientGroup.eq_one_iff x).mpr h)⟩
  map_one' := Subtype.ext (funext fun v => map_one (QuotientGroup.mk' (congruenceAt m v)))
  map_mul' x y := Subtype.ext
    (funext fun v => map_mul (QuotientGroup.mk' (congruenceAt m v)) x y)

@[simp]
theorem diag_apply (x : Kˣ) (v : Place k K) : (diag m x).val v = QuotientGroup.mk x := rfl

/-- Divisors with modulus modulo the diagonal principal relations. -/
abbrev ModulusClasses := modulusDivisors m ⧸ (diag m).range

end FunctionField.RayClass
