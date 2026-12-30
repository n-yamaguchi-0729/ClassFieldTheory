/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ConstantDegree

/-! # Prime-to-characteristic characters and a fixed open subgroup -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- The wild subgroup is invisible to every continuous primary
character away from the characteristic, without a bound on its image. -/
theorem wildSubgroup_le_of_primary {ℓ : ℕ} (hℓ : ℓ.Prime) (he : ℓ ≠ ringChar k)
    (φ : Classes p →+ T) (hc : Continuous φ) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • φ a = 0) :
    wildSubgroup p ≤ φ.ker := by
  apply (wildSubgroup_le_iff p φ.ker).mpr
  intro C
  have ho : IsOpen (φ.ker.comap (fromCurve p C) : Set (CurveClasses C.base)) :=
    (isOpen_discrete ({0} : Set T)).preimage (hc.comp (continuous_fromCurve p C))
  apply (curveWild_le_iff C.base _ ho).mpr
  intro a _
  obtain ⟨n, hn⟩ := hp (fromCurve p C a)
  refine ⟨_, ((Nat.coprime_primes hℓ (CharP.prime_ringChar k)).mpr he).pow_left n, ?_⟩
  change φ (fromCurve p C (ℓ ^ n • a)) = 0
  rw [map_nsmul, map_nsmul, hn]

variable [IsSeparated p]

theorem degree_fieldClass_pos {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) :
    0 < degree p (fieldClass p x) := by
  let : Algebra k E := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have he : Spec.algebraMap k E = x ≫ p := Spec.map_preimage _
  have : Module.Finite k E := Module.Finite.of_finite
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  rw [fieldClass, degree_cycles, degree_fieldPoint p x he.symm]
  exact Int.natCast_pos.mpr Module.finrank_pos

variable [IsIntegral X] [Smooth p] [QuasiCompact p] (z : Spec (.of Ω) ⟶ X)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

include p in
omit [LocallyOfFiniteType p] in
/-- Fixing the value zero on a single field point bounds all the
prime-to-characteristic characters by one finite quotient. -/
theorem exists_open_primeTo {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) :
    ∃ V : OpenAddSubgroup B, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ ringChar k →
      ∀ ψ : B →+ T, Continuous ψ → (∀ a, ∃ m : ℕ, ℓ ^ m • ψ a = 0) →
        ψ (Additive.ofMul (fieldPointFrobenius z x)) = 0 → V.toAddSubgroup ≤ ψ.ker := by
  let t := fieldClass p x
  let H := wildSubgroup p ⊔ AddSubgroup.zmultiples t
  have ho : IsOpen (H : Set (Classes p)) :=
    AddSubgroup.isOpen_mono le_sup_left (isOpen_wildSubgroup p)
  have hn : H.map (degree p) ≠ ⊥ := by
    intro he
    have hm : degree p t ∈ H.map (degree p) :=
      ⟨_, (show AddSubgroup.zmultiples t ≤ H from le_sup_right)
        (AddSubgroup.mem_zmultiples _), rfl⟩
    rw [he, AddSubgroup.mem_bot] at hm
    exact (degree_fieldClass_pos p x).ne' hm
  obtain ⟨V, hV, _⟩ := (tame_correspondence p z ⟨H, ho⟩ le_sup_left hn).1
  change V.toAddSubgroup.comap (reciprocity p z) = H at hV
  refine ⟨V, ?_⟩
  intro ℓ hℓ he ψ hc hp hx
  have hk : H ≤ (ψ.comp (reciprocity p z)).ker := by
    refine sup_le (wildSubgroup_le_of_primary p hℓ he _
      (hc.comp (continuous_reciprocity p z)) (fun a => hp _)) ?_
    apply AddSubgroup.zmultiples_le.mpr
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, show t = fieldClass p x from rfl,
      reciprocity_fieldClass, hx]
  intro a ha
  refine (dense_reciprocity p z).induction_on (p := fun b => b ∈ V → b ∈ ψ.ker)
    a (isClosed_imp V.isOpen (isClosed_singleton.preimage hc)) ?_ ha
  intro b hb
  exact hk (show b ∈ H by rw [← hV]; exact hb)

end HigherDimensionalClassFieldTheory.Wiesend
