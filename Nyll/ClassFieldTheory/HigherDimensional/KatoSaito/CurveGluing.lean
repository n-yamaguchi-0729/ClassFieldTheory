/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveDivisorMap
public import Nyll.SchemeTheory.Nisnevich.Gluing

/-! # Assembling a ray divisor from its local representatives -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

open AlgebraicCurve EtaleFundamentalGroups.Inertia Wiesend.Mixed IsLocalRing

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (I : Modulus j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
local notation "η" => T.fromSpecStalk (genericPoint T) ≫ j

attribute [local instance] dominant_open_generic

local notation "F" => divisorSheaf η I.val
local notation "P" => scalarDivisor η I.val (baseObject D)
local notation "G" => globalDivisors η I.val

open FunctionField.RayClass

local notation "β₀" => RingHom.toAlgebra (baseToFunctionField (j ≫ d))
local notation "V" => (@Place k K _ _ β₀)
local notation "m₀" => curvePlaceModulus d j I
local notation "ξ" w:max => Subtype.val (Equiv.symm E w)
local notation "A" w:max => ((K)ˣ ⧸ @congruenceAt k K _ _ β₀ m₀ w)

variable [SmoothOfRelativeDimension 1 (j ≫ d)]

local notation "Δ" => @modulusDivisors k K _ _ β₀ m₀

omit [SmoothOfRelativeDimension 1 (j ≫ d)] in
private theorem exists_scalar_family (z : (Δ)) :
    ∃ a : D → Additive (K)ˣ,
      ∀ v : V, (QuotientGroup.mk (a (ξ v)).toMul : A v) = z.val v := by
  classical
  have h (x : D) :
      ∃ a : Additive (K)ˣ, ∀ v : V, ξ v = x → (QuotientGroup.mk a.toMul : A v) = z.val v := by
    by_cases hx : ∃ v : V, ξ v = x
    · obtain ⟨v, rfl⟩ := hx
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (z.val v)
      refine ⟨Additive.ofMul b, fun w hw => ?_⟩
      have hw' : w = v := (E).symm.injective (Subtype.ext hw)
      subst w
      exact hb
    · exact ⟨0, fun v hv => (hx ⟨v, hv⟩).elim⟩
  choose a ha using h
  exact ⟨a, fun v => ha _ v rfl⟩

omit [SmoothOfRelativeDimension 1 (j ≫ d)] [IsCurve k (j ≫ d)] in
private theorem exists_open_avoiding_other_places (S : Set V) (hS : S.Finite)
    (x : D) :
    ∃ U : D.Opens, x ∈ U ∧ ∀ v ∈ S, ξ v ∈ U → ξ v = x := by
  let B := {v ∈ S | ξ v ≠ x}
  have hB := hS.subset (show B ⊆ S from fun _ h => h.1)
  let Z := ⋃ v ∈ B, ({ξ v} : Set (D))
  have hZ : IsClosed Z := hB.isClosed_biUnion fun v _ =>
    ((E).symm v).property
  refine ⟨⟨Zᶜ, hZ.isOpen_compl⟩, ?_, ?_⟩
  · intro hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h, he⟩ := Set.mem_iUnion.mp hv
    exact h.2 (Set.mem_singleton_iff.mp he).symm
  · intro v hv h
    by_contra he
    exact h (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨⟨hv, he⟩, rfl⟩⟩)

private theorem scalar_family_compatible (z : (Δ))
    (a : D → Additive (K)ˣ)
    (ha : ∀ v : V, (QuotientGroup.mk (a (ξ v)).toMul : A v) = z.val v)
    (x : D) :
    ∃ U : D.Opens, x ∈ U ∧ ∀ y ∈ U, AgreeAtPoint F y (P (a x)) (P (a y)) := by
  let _ : Algebra k K := β₀
  have hd := (mem_modulusDivisors m₀ z.val).mp z.property
  have hs := finite_localValue_support d j I (P (a x))
  obtain ⟨U, hx, hU⟩ := exists_open_avoiding_other_places d j _ (hd.union hs) x
  refine ⟨U, hx, ?_⟩
  intro y hy
  by_cases he : y = x
  · subst y
    exact AgreeAt.of_eq rfl
  by_cases hy0 : y = genericPoint D
  · subst y
    exact (divisor_zero_generic d j I _).trans (divisor_zero_generic d j I _).symm
  let t : closedPoints D := ⟨y, AlgebraicCurve.isClosed_singleton_of_ne_genericPoint d y hy0⟩
  let v : V := (E) t
  have hξ : ξ v = y := congrArg Subtype.val ((E).symm_apply_apply t)
  have hdv : z.val v = 1 := by
    by_contra h
    exact he (hξ.symm.trans (hU v (Or.inl h) (hξ.symm ▸ hy)))
  have hsv : localValue d j I (P (a x)) v = 1 := by
    by_contra h
    exact he (hξ.symm.trans (hU v (Or.inr h) (hξ.symm ▸ hy)))
  rw [localValue_scalar] at hsv
  have hval := ha v
  rw [hξ] at hval
  have h := (agree_scalars_at_iff d j I v (a x) (a y)).mpr (hsv.trans (hval.trans hdv).symm)
  rwa [hξ] at h

/-- Every finitely supported family of congruence classes is the
family of germs of a global Nisnevich divisor section. -/
theorem toModulusDivisors_surjective : Function.Surjective (toModulusDivisors d j I) := by
  intro z
  obtain ⟨a, ha⟩ := exists_scalar_family d j I z.toMul
  obtain ⟨B, hB, _⟩ := existsUnique_of_local_representatives («F» := F) (U := baseObject D)
    (fun x => P (a x)) (scalar_family_compatible d j I z.toMul a ha)
  refine ⟨B, Additive.toMul.injective (Subtype.ext ?_)⟩
  funext v
  exact ((localValue_eq_mk_iff d j I B v (a (ξ v))).mpr (hB _)).trans (ha v)

/-- Global divisor sections are exactly the local direct sum used in
the ray presentation of the function field. -/
def divisorEquiv : G ≃+ Additive ((Δ)) :=
  AddEquiv.ofBijective (toModulusDivisors d j I)
    ⟨toModulusDivisors_injective d j I, toModulusDivisors_surjective d j I⟩

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
