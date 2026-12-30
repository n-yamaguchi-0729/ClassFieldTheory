/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.CycleMap
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Number-field curves with henselian local coordinates

At each missing place, including every archimedean place, take the
relative algebraic closure of the number field in its completion. At an
interior place only the order of an idèle survives in the presentation.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- Local units of the relative algebraic closure, with the topology
induced by the multiplicative group of the completion. -/
def henselianUnits (L : Type*) [Field L] [Algebra K L] : Subgroup Lˣ where
  carrier := {x | IsAlgebraic K (x : L)}
  one_mem' := isAlgebraic_one
  mul_mem' {a b} ha hb := IsAlgebraic.mul ha hb
  inv_mem' {a} ha := by
    change IsAlgebraic K (↑a⁻¹ : L)
    rw [Units.val_inv_eq_inv_val]
    exact IsAlgebraic.inv ha

/-- The divisor coordinate is unrestricted. All other entries are
required to be algebraic over the number field. -/
def henselianCoordinates : Subgroup (Coordinates K U) :=
  (⨅ w : NumberField.InfinitePlace K,
    (henselianUnits K w.Completion).comap (InfiniteIdeleGroup.component w)).prod
    ((Subgroup.pi Set.univ fun v : {v : V // v ∉ U} =>
      henselianUnits K (v.val.adicCompletion K)).prod ⊤)

theorem mem_henselianCoordinates (a : Coordinates K U) :
    a ∈ henselianCoordinates K U ↔
      (∀ w : NumberField.InfinitePlace K,
        InfiniteIdeleGroup.component w a.1 ∈ henselianUnits K w.Completion) ∧
      ∀ v : {v : V // v ∉ U}, a.2.1 v ∈ henselianUnits K (v.val.adicCompletion K) := by
  simp only [henselianCoordinates, Subgroup.mem_prod, Subgroup.mem_iInf, Subgroup.mem_comap,
    Subgroup.mem_pi, Set.mem_univ, forall_const, Subgroup.mem_top, and_true]

/-- Idèles with henselian coordinates at the missing places. -/
def henselianIdeles : Subgroup I :=
  (henselianCoordinates K U).comap (coordinates K U).toMonoidHom

theorem mem_henselianIdeles (a : I) :
    a ∈ henselianIdeles K U ↔
      (∀ w : NumberField.InfinitePlace K,
        IsAlgebraic K (IdeleGroup.infiniteComponent w a : w.Completion)) ∧
      ∀ v : V, v ∉ U →
        IsAlgebraic K (IdeleGroup.finiteComponent v a : v.adicCompletion K) := by
  rw [henselianIdeles, Subgroup.mem_comap, mem_henselianCoordinates]
  exact ⟨fun h => ⟨h.1, fun v hv => h.2 ⟨v, hv⟩⟩, fun h => ⟨h.1, fun v => h.2 v v.property⟩⟩

theorem interiorUnits_le_henselianIdeles : interiorUnits K U ≤ henselianIdeles K U := by
  rw [← coordinates_ker]
  intro a ha
  exact Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp ha]; exact Subgroup.one_mem _)

theorem principal_le_henselianIdeles : IdeleGroup.principalSubgroup K ≤ henselianIdeles K U := by
  rintro _ ⟨x, rfl⟩
  rw [mem_henselianIdeles]
  exact ⟨fun _ => isAlgebraic_algebraMap (x : K), fun _ _ => isAlgebraic_algebraMap (x : K)⟩

theorem fromIdele_ker_le_henselianIdeles :
    (fromIdele K U).toMonoidHom.ker ≤ henselianIdeles K U := by
  rw [fromIdele_ker]
  exact sup_le (interiorUnits_le_henselianIdeles K U) (principal_le_henselianIdeles K U)

/-- The henselian curve class group inside the usual idèle classes. -/
def henselianClasses : Subgroup (Classes K U) :=
  (henselianIdeles K U).map (fromIdele K U).toMonoidHom

theorem fromIdele_mem_henselianClasses_iff (a : I) :
    fromIdele K U a ∈ henselianClasses K U ↔ a ∈ henselianIdeles K U := by
  change a ∈ (henselianClasses K U).comap (fromIdele K U).toMonoidHom ↔ _
  rw [henselianClasses, Subgroup.comap_map_eq_self (fromIdele_ker_le_henselianIdeles K U)]

variable (hU : Uᶜ.Finite)

theorem fromCoordinates_mem_henselianClasses_iff (c : Coordinates K U) :
    fromCoordinates K U hU c ∈ henselianClasses K U ↔ c ∈ henselianCoordinates K U := by
  obtain ⟨a, rfl⟩ := (isQuotientMap_coordinates K U hU).surjective c
  rw [fromCoordinates_apply, fromIdele_mem_henselianClasses_iff]
  rfl

theorem divisorClass_mem_henselianClasses (d : Divisors K U) :
    divisorClass K U hU d ∈ henselianClasses K U := by
  apply (fromCoordinates_mem_henselianClasses_iff K U hU (1, 1, d)).mpr
  rw [mem_henselianCoordinates]
  exact (mem_henselianCoordinates K U 1).mp (Subgroup.one_mem _)

include hU in
theorem dense_henselianClasses : Dense (henselianClasses K U : Set (Classes K U)) := by
  intro x
  refine closure_mono ?_ (divisorClass_dense K U hU x)
  rintro _ ⟨d, rfl⟩
  exact divisorClass_mem_henselianClasses K U hU d

open CategoryTheory AlgebraicGeometry

theorem cycles_mem_henselianClasses {T : Scheme.{u}} [IsIntegral T]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] (d : ZeroCycle T) :
    (cycles K j d).toMul ∈ henselianClasses K (places K (Set.range j)) :=
  divisorClass_mem_henselianClasses K _ (finite_missing_places K j) (cycleEquiv K j d).toMul

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
