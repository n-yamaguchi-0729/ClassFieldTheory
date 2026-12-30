/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FinitePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RayComparison
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation

/-! # The reduced ray class group of an open arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "A" => Classes K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)

open IdeleGroup ProCGroups.Abelian

variable (hU : Uᶜ.Finite)

local notation "S" => Set.Finite.toFinset hU
local notation "m" => Modulus.finitePart (modulusOfFinset S)

/-- The narrow modulus with multiplicity one at the missing finite places. -/
def tameModulus : Modulus K := Modulus.narrowOfFinite m

open scoped Classical in
theorem tameModulus_apply (v : V) :
    (tameModulus K U hU).finitePart v = if v ∈ U then 0 else 1 := by
  change (m) v = _
  by_cases hv : v ∈ U <;> simp only [modulusOfFinset_apply, Set.Finite.mem_toFinset,
      Set.mem_compl_iff, hv, not_true_eq_false, ↓reduceIte, not_false_eq_true]

theorem map_finiteRayUnits_reduced :
    (finiteRayUnits K m).map q = wildUnits K U := by
  classical
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_partsSubgroup, Subgroup.mem_bot] at hx
    let b (v : V) := finitePlaceIdele v (finiteComponent v x)
    let a := ∏ v ∈ S, b v
    have ha (v : V) (hv : v ∉ U) : finiteComponent v a = finiteComponent v x := by
      rw [show a = ∏ w ∈ S, b w from rfl, map_prod]
      rw [Finset.prod_eq_single_of_mem v (hU.mem_toFinset.mpr hv)]
      · exact finitePlaceIdele_finiteComponent_same v _
      · intro w _ hw
        exact finitePlaceIdele_finiteComponent_of_ne w v _ (Ne.symm hw)
    have hd : x / a ∈ interiorUnits K U := by
      rw [mem_interiorUnits]
      refine ⟨?_, ?_, fun v hv => by rw [map_div, ha v hv, div_self']⟩
      · rw [map_div, hx.1, show a = ∏ v ∈ S, b v from rfl, map_prod,
          Finset.prod_eq_one (fun v _ => infinitePart_finitePlaceIdele v _), div_one]
      · intro v
        change finiteComponent v (x / a) ∈ (v.adicCompletionIntegers K).units
        rw [map_div]
        by_cases hv : v ∈ U
        · have he : finiteComponent v a = 1 := by
            rw [show a = ∏ v ∈ S, b v from rfl, map_prod]
            exact Finset.prod_eq_one fun w hw =>
              finitePlaceIdele_finiteComponent_of_ne w v _ (fun e =>
                (hU.mem_toFinset.mp hw) (e ▸ hv))
          rw [he, div_one]
          exact ClassFieldTheory.rayLocalHigherUnitGroup_le_integralUnits v _ (hx.2 v)
        · rw [ha v hv, div_self']
          exact Subgroup.one_mem _
    have he : fromIdele K U (x / a) = 1 := by
      change x / a ∈ (fromIdele K U).toMonoidHom.ker
      rw [fromIdele_ker]
      exact (le_sup_left : interiorUnits K U ≤ interiorUnits K U ⊔ principalSubgroup K) hd
    rw [map_div, div_eq_one] at he
    change fromIdele K U x ∈ wildUnits K U
    rw [he, show a = ∏ v ∈ S, b v from rfl, map_prod]
    apply Subgroup.prod_mem
    intro v hv
    have hv' := hx.2 v
    rw [modulusOfFinset_apply, ite_eq_left hv] at hv'
    apply le_iSup (localPrincipal K U) v
    refine ⟨_, ⟨_, hv', rfl⟩, ?_⟩
    exact congrArg (fromIdeleClass K U) (toStandardClass_finitePlaceIdele v _).symm
  · apply (wildUnits_le_iff K U _).mpr
    intro v
    apply le_trans _ (Subgroup.le_comap_map _ _)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨finitePlaceIdele v x, ?_, toStandardClass_finitePlaceIdele v x⟩
    rw [SetLike.mem_coe, mem_partsSubgroup, Subgroup.mem_bot]
    refine ⟨infinitePart_finitePlaceIdele _ _, fun w => ?_⟩
    change finiteComponent w (finitePlaceIdele v x) ∈
      ClassFieldTheory.rayLocalHigherUnitGroup w ((m) w)
    by_cases hw : w = v
    · subst w
      rw [finitePlaceIdele_finiteComponent_same]
      apply ClassFieldTheory.rayLocalHigherUnitGroup_antitone v _ hx
      rw [modulusOfFinset_apply]
      split <;> simp only [Std.le_refl, zero_le]
    · rw [finitePlaceIdele_finiteComponent_of_ne _ _ _ hw]
      exact Subgroup.one_mem _

local notation "N" => tameModulus K U hU
local notation "D" => Subgroup.connectedComponentOfOne A
local notation "P" => wildUnits K U

theorem map_tameModulus :
    (N).congruenceSubgroup.map q = P ⊔ D := by
  have ho : IsOpen (((N).congruenceSubgroup.map q) : Set A) :=
    isOpenMap_fromIdeleClass K U _ (isOpen_congruenceSubgroup N)
  have hd : D ≤ (N).congruenceSubgroup.map q :=
    isPreconnected_connectedComponent.subset_isClopen
      ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ ⟨1, mem_connectedComponent, Subgroup.one_mem _⟩
  have he : (N).congruenceSubgroup.map q =
      P ⊔ (Subgroup.connectedComponentOfOne C).map q := by
    rw [tameModulus, narrow_eq_sup_component, Subgroup.map_sup, map_finiteRayUnits_reduced]
  refine le_antisymm (he.le.trans (sup_le_sup_left ?_ _))
    (sup_le (le_sup_left.trans he.ge) hd)
  rintro _ ⟨a, ha, rfl⟩
  have hc : Continuous (fromIdeleClass K U) := (fromIdeleClass K U).continuous
  have h := hc.mapsTo_connectedComponent 1 ha
  rw [map_one] at h
  exact h

include hU in
theorem isOpen_wildUnits_sup_component : IsOpen ((P ⊔ D : Subgroup A) : Set A) := by
  rw [← map_tameModulus K U hU]
  exact isOpenMap_fromIdeleClass K U _ (isOpen_congruenceSubgroup N)

theorem interior_le_tameModulus : interiorUnitClasses K U ≤ (N).congruenceSubgroup := by
  apply le_trans _ (finiteRayUnits_le_narrow K m)
  apply interiorUnitClasses_le_finiteRayUnits
  intro v hv
  classical
  simp only [modulusOfFinset_apply, Set.Finite.mem_toFinset, Set.mem_compl_iff, hv,
      not_true_eq_false, ↓reduceIte]

/-- Specialization of the original curve classes to the reduced narrow ray level. -/
def toTameRay : A →ₜ* RayClassGroup N :=
  reciprocityLift (interiorUnitClasses K U) (toNarrowRay K m)
    (interior_le_tameModulus K U hU |>.trans (QuotientGroup.ker_mk' _).symm.le)

theorem toTameRay_ker : (toTameRay K U hU).toMonoidHom.ker = P ⊔ D := by
  rw [← map_tameModulus K U hU]
  apply Subgroup.comap_injective (f := q) (surjective_fromIdeleClass K U)
  rw [Subgroup.comap_map_eq, fromIdeleClass_ker, sup_eq_left.mpr (interior_le_tameModulus K U hU)]
  exact QuotientGroup.ker_mk' _

/-- The tame component quotient of an open arithmetic curve, in
classical ray class coordinates including all real signs. -/
def tameRayEquiv : ((A ⧸ P) ⧸ Subgroup.connectedComponentOfOne (A ⧸ P)) ≃ₜ* RayClassGroup N := by
  have : DiscreteTopology (RayClassGroup N) := discrete_narrowRay K m
  have he := toTameRay_ker K U hU
  apply componentEquivOfLift P (toTameRay K U hU) (le_sup_left.trans he.ge) he
  have hq : Topology.IsQuotientMap ((toTameRay K U hU) ∘ (fromIdeleClass K U)) :=
    QuotientGroup.isQuotientMap_mk (N).congruenceSubgroup
  have ho : IsOpenMap (toTameRay K U hU) := fun _ _ => isOpen_discrete _
  exact ho.isQuotientMap (toTameRay K U hU).continuous (Function.Surjective.of_comp hq.surjective)

@[simp]
theorem tameRayEquiv_mk (a : C) :
    tameRayEquiv K U hU (QuotientGroup.mk (QuotientGroup.mk (fromIdeleClass K U a))) =
      QuotientGroup.mk a := rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
