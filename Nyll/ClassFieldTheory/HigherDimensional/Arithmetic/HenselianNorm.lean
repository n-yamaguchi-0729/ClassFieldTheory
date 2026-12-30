/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Henselian
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormCycles
public import Nyll.ValuedFieldTheory.LocalField.NormUnits
import Mathlib.RingTheory.Norm.Transitivity

/-! # Norms on henselian number-field curve classes

For a pair of places in a finite extension, the norm from one
completion to the other carries algebraic elements to algebraic
elements. This applies without a Galois or unramifiedness assumption.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V

omit [Algebra K L] [FiniteDimensional K L] in
/-- The norm of an algebraic element is algebraic. Restricting to
the prime field avoids a choice of tower of completion embeddings. -/
theorem normUnits_mem_henselianUnits {F E : Type*} [Field F] [Field E]
    [Algebra K F] [Algebra L E] [Algebra F E]
    (x : Eˣ) (hx : x ∈ henselianUnits L E) :
    LocalFieldTheory.normUnits F E x ∈ henselianUnits K F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have hi := isAlgebraic_iff_isIntegral.mp ((show IsAlgebraic L (x : E) from hx).restrictScalars ℚ)
  exact (isAlgebraic_iff_isIntegral.mpr (Algebra.isIntegral_norm F hi)).tower_top K

include h in
theorem norm_mem_henselianIdeles (a : IdeleGroup L) (ha : a ∈ henselianIdeles L V) :
    IdeleGroup.norm K L a ∈ henselianIdeles K U := by
  obtain ⟨hi, hf⟩ := (mem_henselianIdeles L V a).mp ha
  apply (mem_henselianIdeles K U _).mpr
  constructor
  · intro v
    change infiniteComponent v (IdeleGroup.norm K L a) ∈ henselianUnits K v.Completion
    rw [infiniteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro w _
    have : w.val.val.LiesOver v.val :=
      ⟨congrArg (fun q : NumberField.InfinitePlace K => q.val) w.property⟩
    let : Algebra v.Completion w.val.Completion :=
      AbsoluteValue.Completion.algebraOfLiesOver v.val w.val.val
    apply normUnits_mem_henselianUnits K L
    exact hi w.val
  · intro v hv
    change finiteComponent v (IdeleGroup.norm K L a) ∈ henselianUnits K (v.adicCompletion K)
    rw [finiteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro w _
    let : Algebra (v.adicCompletion K) (w.val.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v w).toAlgebra
    apply normUnits_mem_henselianUnits K L
    exact hf w.val (fun hw => hv (w.property ▸ h w.val hw))

theorem classNorm_mem_henselianClasses (x : B) (hx : x ∈ henselianClasses L V) :
    classNorm K L U V h x ∈ henselianClasses K U := by
  obtain ⟨a, rfl⟩ := surjective_fromIdele L V x
  rw [classNorm_fromIdele, fromIdele_mem_henselianClasses_iff]
  exact norm_mem_henselianIdeles K L U V h a ((fromIdele_mem_henselianClasses_iff L V a).mp hx)

/-- The continuous norm on henselian classes, using the actual field
norms on the archimedean and finite local groups. -/
def henselianNorm : henselianClasses L V →ₜ* henselianClasses K U where
  toMonoidHom := ((classNorm K L U V h).toMonoidHom.comp
    (henselianClasses L V).subtype).codRestrict _ fun x =>
      classNorm_mem_henselianClasses K L U V h x x.property
  continuous_toFun := ((classNorm K L U V h).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_henselianNorm (x : henselianClasses L V) :
    (henselianNorm K L U V h x : C) = classNorm K L U V h x := rfl

theorem henselianNorm_fromHenselianIdele (a : henselianIdeles L V) :
    henselianNorm K L U V h (fromHenselianIdele L V a) =
      fromHenselianIdele K U ⟨IdeleGroup.norm K L a,
        norm_mem_henselianIdeles K L U V h a a.property⟩ :=
  Subtype.ext (classNorm_fromIdele K L U V h a)

open CategoryTheory AlgebraicGeometry

theorem henselianNorm_cycles {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X) [JacobsonSpace X] [LocallyOfFiniteType f]
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))) (d : ZeroCycle Y) :
    henselianNorm K L _ _ (maps_places K L j i f hf)
      ⟨_, cycles_mem_henselianClasses L i d⟩ =
      ⟨_, cycles_mem_henselianClasses K j (ZeroCycle.push f d)⟩ :=
  Subtype.ext (push_cycles K L j i f hf d)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
