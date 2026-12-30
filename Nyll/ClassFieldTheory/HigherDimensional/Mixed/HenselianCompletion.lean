/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianReciprocity
public import Nyll.ProCGroups.Abelian.CompletionCorrespondence
public import Nyll.ProCGroups.Abelian.DenseCompletion

public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Profinite arithmetic reciprocity in both local presentations

Completion uses all continuous finite quotients of the indicated
topology. Neither class group is silently replaced by a separated
quotient. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π
local notation "ρ" => henselianReciprocity p z

open LocalClassFieldTheory

local instance : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)

local notation "Ĉ" => TopologicalProfiniteCompletion (Multiplicative (Classes p))
local notation "Ĥ" => TopologicalProfiniteCompletion (Multiplicative (HenselianClasses p))
local notation "η" => topologicalProfiniteCompletionMap (Multiplicative (Classes p))
local notation "ι" => topologicalProfiniteCompletionMap (Multiplicative (HenselianClasses p))

omit [IsIntegral X] in
/-- Kerz 10.1 also identifies the two profinite completions. This
comparison works for singular, reducible and nonreduced schemes. -/
def henselianCompletionEquiv : Ĥ ≃ₜ* Ĉ :=
  completionEquivOfDense (henselianInclusion p) (continuous_henselianInclusion p)
    (dense_henselianInclusion p) fun U =>
      ⟨(henselianOpenEquiv p).symm U, AddSubgroup.ext (mem_henselianOpenEquiv_symm p U)⟩

omit [IsIntegral X] in
@[simp]
theorem henselianCompletionEquiv_apply (a : HenselianClasses p) :
    henselianCompletionEquiv p (ι (Multiplicative.ofAdd a)) =
      η (Multiplicative.ofAdd (henselianInclusion p a)) :=
  completionEquivOfDense_map (henselianInclusion p) (continuous_henselianInclusion p)
    (dense_henselianInclusion p) (fun U =>
      ⟨(henselianOpenEquiv p).symm U, AddSubgroup.ext (mem_henselianOpenEquiv_symm p U)⟩) a

namespace ArithmeticSequence

variable {p z} (h : ArithmeticSequence p z)

/-- Arithmetic reciprocity on the completion of Wiesend's original group. -/
def profiniteEquiv (h : ArithmeticSequence p z) : Ĉ ≃ₜ* Π :=
  completionEquivOfCorrespondence (reciprocity p z) (continuous_reciprocity p z)
    h.surjective.denseRange (fun H _ => h.corresponds H)

@[simp]
theorem profiniteEquiv_apply (x : Classes p) :
    h.profiniteEquiv (η (Multiplicative.ofAdd x)) = (reciprocity p z x).toMul :=
  completionEquivOfCorrespondence_map (reciprocity p z) (continuous_reciprocity p z)
    h.surjective.denseRange (fun H _ => h.corresponds H) x

/-- Henselian reciprocity becomes a topological isomorphism on the
profinite completion of the actual henselian presentation. -/
def henselianProfiniteEquiv (h : ArithmeticSequence p z) : Ĥ ≃ₜ* Π :=
  completionEquivOfCorrespondence ρ (continuous_henselianReciprocity p z)
    h.dense_henselianReciprocity (fun H _ => h.henselian_corresponds H)

@[simp]
theorem henselianProfiniteEquiv_apply (a : HenselianClasses p) :
    h.henselianProfiniteEquiv (ι (Multiplicative.ofAdd a)) = (ρ a).toMul :=
  completionEquivOfCorrespondence_map ρ (continuous_henselianReciprocity p z)
    h.dense_henselianReciprocity (fun H _ => h.henselian_corresponds H) a

@[simp]
theorem henselianProfiniteEquiv_symm_frobenius (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    h.henselianProfiniteEquiv.symm (closedPointFrobenius z x) =
      ι (Multiplicative.ofAdd (henselianCycles p (ZeroCycle.point x))) := by
  intro
  apply h.henselianProfiniteEquiv.injective
  rw [ContinuousMulEquiv.apply_symm_apply, henselianProfiniteEquiv_apply,
    henselianReciprocity_point]
  rfl

/-- The two profinite reciprocity maps intertwine the intrinsic comparison. -/
theorem profiniteEquiv_henselianCompletionEquiv (x : Ĥ) :
    h.profiniteEquiv (henselianCompletionEquiv p x) = h.henselianProfiniteEquiv x := by
  have he : h.profiniteEquiv ∘ henselianCompletionEquiv p = ⇑h.henselianProfiniteEquiv := by
    have hd := topologicalProfiniteCompletionMap_denseRange (Multiplicative (HenselianClasses p))
    refine hd.equalizer
      (h.profiniteEquiv.continuous.comp (henselianCompletionEquiv p).continuous)
      h.henselianProfiniteEquiv.continuous ?_
    funext a
    change h.profiniteEquiv (henselianCompletionEquiv p (ι (Multiplicative.ofAdd a.toAdd))) =
      h.henselianProfiniteEquiv (ι (Multiplicative.ofAdd a.toAdd))
    rw [henselianCompletionEquiv_apply, profiniteEquiv_apply, henselianProfiniteEquiv_apply]
    rfl
  exact congrFun he x

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
