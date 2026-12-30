/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocal
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap

/-! # Divisors of rational local classes with modulus

The group of Cartier data on the arithmetic curve is a finite-support
family of local rational functions modulo the local congruence units.
Global rational functions give the diagonal principal relations.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

local notation "V" => HeightOneSpectrum (𝓞 K)

open RayClass ClassFieldTheory

local notation "A" v:max => Kˣ ⧸ congruenceAt K I v

/-- The direct sum over the closed points of the local congruence quotients. -/
def modulusDivisors : Subgroup (∀ v : V, A v) where
  carrier := {a | {v | a v ≠ 1}.Finite}
  one_mem' := Set.finite_empty.subset fun _ h => (h rfl).elim
  mul_mem' {a b} ha hb := by
    refine (Set.Finite.union ha hb).subset ?_
    intro v hv
    by_contra hh
    obtain ⟨ha', hb'⟩ := not_or.mp hh
    apply hv
    change a v * b v = 1
    rw [not_ne_iff.mp ha', not_ne_iff.mp hb']
    exact one_mul (1 : A v)
  inv_mem' {a} ha := by
    refine Set.Finite.subset ha ?_
    exact fun v hv h => hv (show (a v)⁻¹ = 1 by rw [h, inv_one])

theorem mem_modulusDivisors (a : ∀ v : V, A v) :
    a ∈ modulusDivisors K I ↔ {v | a v ≠ 1}.Finite := Iff.rfl

theorem finite_notMem_congruenceAt (x : Kˣ) : {v | x ∉ congruenceAt K I v}.Finite := by
  let a := IdeleGroup.principalIdele K x
  have hf := FiniteIdeleGroup.finite_nonLocalUnits (IdeleGroup.finiteCoordinates a)
  refine (hf.union (rayModulus K I).finitePart.support.finite_toSet).subset ?_
  intro v hv
  by_contra hh
  obtain ⟨ha, hm⟩ := not_or.mp hh
  apply hv
  change IdeleGroup.finiteCoordinates a v ∈ rayLocalHigherUnitGroup v
    ((rayModulus K I).finitePart v)
  rw [Finsupp.notMem_support_iff.mp hm, rayLocalHigherUnitGroup_zero]
  exact not_not.mp ha

/-- The principal divisor of a rational function, including its local
unit classes at every point of the modulus. -/
def diag : Kˣ →* modulusDivisors K I where
  toFun x := ⟨fun v => QuotientGroup.mk x, by
    apply (mem_modulusDivisors K I _).mpr
    refine (finite_notMem_congruenceAt K I x).subset ?_
    exact fun v hv h => hv ((QuotientGroup.eq_one_iff x).mpr h)⟩
  map_one' := Subtype.ext (funext fun v => map_one (QuotientGroup.mk' (congruenceAt K I v)))
  map_mul' x y := Subtype.ext
    (funext fun v => map_mul (QuotientGroup.mk' (congruenceAt K I v)) x y)

@[simp]
theorem diag_apply (x : Kˣ) (v : V) : (diag K I x).val v = QuotientGroup.mk x := rfl

/-- Commutativity for the dependent product subgroup, used to form the
quotient and its transition maps. -/
instance modulusDivisors_isMulCommutative : IsMulCommutative (modulusDivisors K I) :=
  IsMulCommutative.of_comm fun a b => mul_comm a b

/-- The quotient by global principal divisors in the local presentation. -/
abbrev ModulusClasses := modulusDivisors K I ⧸ (diag K I).range

/-- Projection to the local factor. -/
def modulusAt (v : V) : modulusDivisors K I →* A v where
  toFun a := a.val v
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- Inclusion of one local factor, extended by one at the other places. -/
def modulusPoint (v : V) : A v →* modulusDivisors K I where
  toFun x := ⟨Pi.mulSingle v x, by
    apply (mem_modulusDivisors K I _).mpr
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    by_contra h
    exact hw (Pi.mulSingle_eq_of_ne (M := fun u : V => A u) h x)⟩
  map_one' := Subtype.ext (Pi.mulSingle_one v)
  map_mul' x y := Subtype.ext (Pi.mulSingle_mul (f := fun u : V => A u) v x y)

@[simp]
theorem modulusAt_point (v : V) (x : A v) :
    modulusAt K I v (modulusPoint K I v x) = x := by
  classical
  exact Pi.mulSingle_eq_same (M := fun u : V => A u) v x

theorem modulusAt_point_of_ne {v w : V} (h : w ≠ v) (x : A v) :
    modulusAt K I w (modulusPoint K I v x) = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne (M := fun u : V => A u) h x

/-- Any finite set containing the support gives the same decomposition
into local symbols. -/
theorem prod_modulusPoint_eq (a : modulusDivisors K I) (s : Finset V)
    (hs : ∀ v ∉ s, a.val v = 1) :
    ∏ v ∈ s, modulusPoint K I v (a.val v) = a := by
  classical
  apply Subtype.ext
  funext w
  change modulusAt K I w _ = a.val w
  rw [map_prod, Finset.prod_eq_single w, modulusAt_point]
  · intro v _ hv
    exact modulusAt_point_of_ne K I (Ne.symm hv) _
  · intro hw
    rw [modulusAt_point, hs w hw]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
