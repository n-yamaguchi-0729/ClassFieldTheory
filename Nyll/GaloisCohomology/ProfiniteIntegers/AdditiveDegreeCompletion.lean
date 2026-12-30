/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeCompletion

/-! # Completion for an additive source of integral degrees -/

public section

universe u v

open LocalClassFieldTheory ProCGroups

namespace ClassFormation

variable {A : Type u} [AddCommGroup A] {G : Type v} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (d : A →+ ℤ) (f : A →+ Additive G)
    (δ : G →ₜ* Multiplicative ZHat) (hδ : ∀ a, (δ (f a).toMul).toAdd = (d a : ZHat))
    [Finite d.ker] (ht : ∃ a, 0 < d a)
    (hi : Function.Injective f)

omit [T2Space G] in
include ht hi hδ in
/-- Completion still separates points for an injective additive map
compatible with a nonzero integral degree of finite kernel. -/
theorem additive_degree_completion_injective :
    Function.Injective (abstractCompletionHom f.toMultiplicativeLeft) := by
  obtain ⟨a, ha⟩ := ht
  have : Finite d.toMultiplicative.ker := inferInstanceAs (Finite d.ker)
  refine degree_completion_injective d.toMultiplicative f.toMultiplicativeLeft δ
    (fun x ↦ hδ x.toAdd) (t := Multiplicative.ofAdd a) ha ?_
  intro x _ hx
  exact Multiplicative.ext (hi (Additive.toMul.injective
    (hx.trans (congrArg Additive.toMul (map_zero f)).symm)))

end ClassFormation
