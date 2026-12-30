/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeSequence

/-! # Relative norm groups and open subgroups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)}
    [Smooth p] [IsSeparated p] [QuasiCompact p] {g : X ⟶ R} {z : Spec (.of Ω) ⟶ X}

local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g
local notation "d₀" => relativeDegree p g
local notation "ρ" => relativeReciprocity p g z

theorem isOpen_relativeNorm (W : FiniteEtale X) [ConnectedSpace W.left] :
    IsOpen (relativeNorm p g W : Set A) := by
  rw [relativeNorm_eq]
  have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  exact ho _ (isOpen_normSubgroup p W)

namespace RelativeCorrespondence

variable (h : RelativeCorrespondence p g z) (N : AddSubgroup (RelativeClasses p g))

include h

theorem finite_quotient_iff (ho : IsOpen (N : Set A)) :
    Finite (A ⧸ N) ↔ N.map d₀ ≠ ⊥ := by
  refine ⟨?_, fun hn => (h ⟨N, ho⟩ hn).2⟩
  have hd : (d₀).range ≠ ⊥ := by
    obtain ⟨t, ht⟩ := exists_positive_cycle p
    intro he
    have hm : d₀ (q (cycles p t)) ∈ (d₀).range := ⟨_, rfl⟩
    rw [he, AddSubgroup.mem_bot, relativeDegree_mk, degree_cycles] at hm
    exact ht.ne' hm
  exact fun hf => ((finite_quotient_iff_degree _ N hd).mp hf).2

/-- A relative open subgroup of finite index is realized by an
abelian cover tame at every place with centre on the base. -/
theorem exists_abelian_cover (ho : IsOpen (N : Set A)) [hf : Finite (A ⧸ N)] :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      RelativeTameCover p g V ∧ relativeNorm p g V = N := by
  have hd := (h.finite_quotient_iff N ho).mp hf
  obtain ⟨U, he, _⟩ := (h ⟨N, ho⟩ hd).1
  have hn : U.toAddSubgroup.comap ρ = N := he
  have hN : Corresponds (reciprocity p z) (N.comap q) := by
    apply corresponds_of_dense _ _ (dense_reciprocity p z)
    refine ⟨OpenAddSubgroup.comap (toRelative p g z).toMonoidHom.toAdditive
      (toRelative p g z).continuous U, ?_⟩
    rw [← hn]
    rfl
  obtain ⟨V, hv, ha, hvn, _⟩ := exists_abelian_cover_of_corresponds z _ hN
  refine ⟨V, hv, ha, ?_, ?_⟩
  · rw [relativeTameCover_iff_wild_le, hvn]
    intro a ha
    change q a ∈ N
    rw [show q a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha]
    exact N.zero_mem
  · rw [relativeNorm_eq, hvn,
      AddSubgroup.map_comap_eq_self_of_surjective (surjective_relativeQuotient p g)]

theorem norm_iff :
    (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ RelativeTameCover p g W ∧
      relativeNorm p g W = N) ↔ IsOpen (N : Set A) ∧ Finite (A ⧸ N) := by
  constructor
  · rintro ⟨W, _, ht, rfl⟩
    exact ⟨isOpen_relativeNorm W, (ht.index (Classical.arbitrary X)).1⟩
  · rintro ⟨ho, hf⟩
    obtain ⟨V, _, _, ht, he⟩ := h.exists_abelian_cover N ho
    exact ⟨V, connectedSpace_left_of_isConnected V, ht, he⟩

end RelativeCorrespondence

end HigherDimensionalClassFieldTheory.Wiesend
