/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.FiniteExtensions
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Bounded quotients from unramified generic fields -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial
open scoped IntermediateField

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [IsGalois K Ω]

omit [IsGalois K Ω] in
private lemma normal_field_eq {E L : IntermediateField K Ω} [Normal K E]
    (e : E ≃ₐ[K] L) : E = L := by
  let f := L.val.comp e.toAlgHom
  rw [← f.fieldRange_of_normal]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

/-- Only finitely many normal quotients of bounded order occur in a continuous
quotient of the generic Galois group whose finite subextensions are unramified
on the normal polynomial charts. -/
theorem finite_normal_quotients [IsAlgClosed k] [Algebra k Ω] [IsScalarTower k K Ω]
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    {G : Type*} [Group G] [TopologicalSpace G] (π : Gal(Ω/K) →ₜ* G)
    (hs : Function.Surjective π)
    (hu : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      π.toMonoidHom.ker ≤ E.fixingSubgroup → ∀ O : LineOrder k K, Nonempty (ExtendedOrder O E))
    (N : ℕ) : Set.Finite {U : OpenNormalSubgroup G | U.toSubgroup.index ≤ N} := by
  classical
  let I := {U : OpenNormalSubgroup G | U.toSubgroup.index ≤ N}
  let H (i : I) : OpenSubgroup Gal(Ω/K) :=
    OpenSubgroup.comap π.toMonoidHom π.continuous i.val.toOpenSubgroup
  let L (i : I) := IntermediateField.fixedField (H i).toSubgroup
  have hn (i : I) : (H i).toSubgroup.Normal :=
    Subgroup.Normal.comap i.val.isNormal' π.toMonoidHom
  have hfix (i : I) : (L i).fixingSubgroup = (H i).toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(H i).toSubgroup, (H i).isClosed⟩
  have hfin (i : I) : FiniteDimensional K (L i) :=
    (InfiniteGalois.isOpen_iff_finite (L i)).mp (by rw [hfix]; exact (H i).isOpen)
  have hb (i : I) : Module.finrank K (L i) ≤ N := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, OpenSubgroup.toSubgroup_comap,
      Subgroup.index_comap_of_surjective _ (f := π.toMonoidHom) hs]
    exact i.property
  have hd (i j : I) (h : Nonempty (L i ≃ₐ[K] L j)) : i = j := by
    obtain ⟨e⟩ := h
    have : IsGalois K (L i) := IsGalois.of_fixedField_normal_subgroup _
    have eq : (H i).toSubgroup = (H j).toSubgroup := by
      rw [← hfix, ← hfix, normal_field_eq e]
    apply Subtype.ext
    apply OpenNormalSubgroup.toSubgroup_injective
    apply SetLike.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact show y ∈ (H i).toSubgroup ↔ y ∈ (H j).toSubgroup by rw [eq]
  obtain ⟨O, Q, hp, hr⟩ := exists_reciprocal_orders ht
  have he (V : LineOrder k K) (i : I) : Nonempty (ExtendedOrder V (L i)) := by
    refine hu _ ?_ _
    rw [hfix]
    intro x hx
    change π.toMonoidHom x ∈ i.val.toSubgroup
    rw [MonoidHom.mem_ker.mp hx]
    exact i.val.toSubgroup.one_mem
  exact finite_extended_orders (L := fun i ↦ L i) hp hr
    (fun i ↦ (he O i).some) (fun i ↦ (he Q i).some) N hb hd

end Algebra.CurveCovers
