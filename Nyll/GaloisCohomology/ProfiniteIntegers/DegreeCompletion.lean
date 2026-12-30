/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.IntegralFiber
public import Nyll.ProCGroups.Completion.AbstractHom

/-! # A profinite completion criterion using an integral degree -/

@[expose] public section

noncomputable section

universe u v

open LocalClassFieldTheory ProCGroups

namespace ClassFormation

variable {A : Type u} [Group A] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (d : A →* Multiplicative ℤ)
    (f : A →* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

omit [T2Space G] in
include hδ in
/-- A finite kernel of the integer degree prevents new elements of the kernel
from appearing upon completion. Injectivity on degree zero is enough. -/
theorem degree_completion_injective [Finite d.ker] {t : A} (ht : 0 < (d t).toAdd)
    (hi : ∀ a ∈ d.ker, f a = 1 → a = 1) : Function.Injective (abstractCompletionHom f) := by
  let η := abstractProfiniteCompletionMapMonoidHom A
  have hd : DenseRange η := ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of A)
  let F := abstractCompletionHom f
  let δ' := δ.comp F
  have he (a : A) : (δ' (η a)).toAdd = ((d a).toAdd : ZHat) := by
    change (δ (abstractCompletionHom f (abstractProfiniteCompletionMapMonoidHom A a))).toAdd = _
    rw [abstractCompletionHom_apply, hδ]
  change Function.Injective F.toMonoidHom
  rw [← MonoidHom.ker_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hx' : F x = 1 := hx
  have h0 : (δ' x).toAdd = ((0 : ℤ) : ZHat) := by
    change (δ (F x)).toAdd = _
    rw [hx', map_one, Int.cast_zero]
    rfl
  obtain ⟨a, ha, rfl⟩ := integral_degree_fiber d η δ' he ht (hd x) 0 h0
  have hfa : f a = 1 := (abstractCompletionHom_apply f a).symm.trans hx'
  rw [hi a (MonoidHom.mem_ker.mpr (Multiplicative.ext ha)) hfa, map_one]
  exact Subgroup.one_mem _

/-- A dense map with this degree and injectivity on its finite degree-zero
part gives the profinite completion of the whole source. -/
def degreeCompletionEquiv [Finite d.ker] {t : A} (ht : 0 < (d t).toAdd)
    (hi : ∀ a ∈ d.ker, f a = 1 → a = 1) (hd : DenseRange f) :
    AbstractProfiniteCompletion A ≃ₜ* G := by
  let e := MulEquiv.ofBijective (abstractCompletionHom f).toMonoidHom
    ⟨degree_completion_injective d f δ hδ ht hi, abstractCompletionHom_surjective f hd⟩
  exact ⟨e, (abstractCompletionHom f).continuous,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
      (abstractCompletionHom f).continuous⟩

/-- The completion isomorphism extends the given homomorphism on the nose. -/
@[simp]
theorem degreeCompletionEquiv_apply [Finite d.ker] {t : A} (ht : 0 < (d t).toAdd)
    (hi : ∀ a ∈ d.ker, f a = 1 → a = 1) (hd : DenseRange f) (a : A) :
    degreeCompletionEquiv d f δ hδ ht hi hd (abstractProfiniteCompletionMapMonoidHom A a) = f a :=
  abstractCompletionHom_apply f a

end ClassFormation
