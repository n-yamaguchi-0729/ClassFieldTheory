/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormPrime
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.CycleMap

/-! # The idèle norm on actual zero cycles of arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

local notation "U" => places K (Set.range j)
local notation "V" => places L (Set.range i)
local notation "C" => Classes K U
local notation "B" => Classes L V

omit [IsIntegral X] [IsIntegral Y] [FiniteDimensional K L] in
omit [IsOpenImmersion j] in
include hf in
theorem maps_places : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U := by
  intro w hw
  let b : V := ⟨w, hw⟩
  refine ⟨f (primePoint L i b).val, ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, primePoint_image]
  rfl

/-- The norm along the original map of opens. -/
def push : B →ₜ* C := classNorm K L U V (maps_places K L j i f hf)

omit [IsIntegral X] [IsIntegral Y] [FiniteDimensional K L] in
include hf in
theorem primePoint_below (w : V) :
    f (primePoint L i w).val =
      (primePoint K j ⟨finitePlaceBelow w.val, maps_places K L j i f hf _ w.property⟩).val := by
  apply j.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, primePoint_image, primePoint_image]
  rfl

omit [IsIntegral X] [IsIntegral Y] [FiniteDimensional K L] in
include hf in
/-- The scheme-theoretic residue degree agrees with the number-theoretic one. -/
theorem prime_residueDegree (w : V) :
    f.residueDegree (primePoint L i w).val = w.val.asIdeal.inertiaDeg (𝓞 K) := by
  let v : U := ⟨finitePlaceBelow w.val, maps_places K L j i f hf _ w.property⟩
  have : Module.Finite (𝓞 K) (𝓞 L) := HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
  have : w.val.asIdeal.LiesOver v.val.asIdeal := ⟨rfl⟩
  have := finite_residueField L i (primePoint L i w)
  have hd := f.card_residueField_pow (primePoint L i w).val
  rw [show f (primePoint L i w).val = (primePoint K j v).val from primePoint_below K L j i f hf w,
    Nat.card_congr (primeResidueEquiv K j v).toEquiv,
    Nat.card_congr (primeResidueEquiv L i w).toEquiv] at hd
  have hn : 1 < Nat.card (𝓞 K ⧸ v.val.asIdeal) := Finite.one_lt_card
  apply (Nat.pow_right_inj hn).mp
  rw [← hd, ← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard, Ideal.absNorm_pow_inertiaDeg]

omit [IsIntegral X] [IsIntegral Y] [FiniteDimensional K L] in
include hf in
omit [IsOpenImmersion j] in
theorem locallyOfFiniteType_map : LocallyOfFiniteType f := by
  have : Module.Finite (𝓞 K) (𝓞 L) := HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (f ≫ j) := by
    rw [hf]
    infer_instance
  exact locallyOfFiniteType_of_comp f j

include j in
omit [IsIntegral X] in
theorem jacobson_open : JacobsonSpace X := by
  have := jacobson_spec_integers K
  exact LocallyOfFiniteType.jacobsonSpace j

/-- Norms agree with the cycle pushforward, on every arithmetic zero cycle. -/
theorem push_cycles [JacobsonSpace X] [LocallyOfFiniteType f] (a : ZeroCycle Y) :
    push K L j i f hf (cycles L i a).toMul = (cycles K j (ZeroCycle.push f a)).toMul := by
  have he : (push K L j i f hf).toMonoidHom.toAdditive.comp (cycles L i) =
      (cycles K j).comp (ZeroCycle.push f) := by
    apply ZeroCycle.hom_ext
    intro x
    obtain ⟨w, rfl⟩ := (primePoint_bijective L i).surjective x
    let v : U := ⟨finitePlaceBelow w.val, maps_places K L j i f hf _ w.property⟩
    have hw : f.onClosedPoints (primePoint L i w) = primePoint K j v :=
      Subtype.ext (primePoint_below K L j i f hf w)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ZeroCycle.push_point, hw,
      prime_residueDegree K L j i f hf, map_nsmul, cycles_prime, cycles_prime]
    exact congrArg Additive.ofMul (classNorm_prime K L U V (maps_places K L j i f hf) _ w.property)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
