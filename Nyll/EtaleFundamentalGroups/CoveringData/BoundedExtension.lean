/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.RuleDescent

/-! # Extending a splitting rule across missing points with an order bound -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable {D : SplittingRule X}

variable [IsIntegral Y] {n : ℕ}

/-- A finite representation on the target, of order at most `n`, which
induces exactly the prescribed splitting tests on the source. -/
def ExtendsOver (D : SplittingRule X) (i : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [IsSepClosed F] (z : Spec (.of F) ⟶ Y),
    ∃ (Q : Type (u + 1)) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q)
      (_ : DiscreteTopology Q) (_ : Nat.card Q ≤ n) (χ : π₁ᵉᵗ(z) →ₜ* Q),
        ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) {g},
          IsFieldFrobenius z (x ≫ i) g → (χ g = 1 ↔ D.splits x)

variable [IsIntegral X] (i : X ⟶ Y) {w : Spec (.of Ω) ⟶ X}

/-- A representation on the target agreeing after restriction suffices,
regardless of the original choice of geometric point. -/
theorem extendsOver_of_map {Q : Type (u + 1)} [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (hn : Nat.card Q ≤ n) (χ : π₁ᵉᵗ(w ≫ i) →ₜ* Q)
    (h : D.Fits (ker (χ.comp (fundamentalGroupHom i w)))) : D.ExtendsOver i n := by
  intro F _ _ z
  let s := (nonempty_fiber_iso z (w ≫ i)).some
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, hn,
    χ.comp (ContinuousMonoidHom.ofClass (continuousConjAut s)), ?_⟩
  intro K _ _ x g hg
  obtain ⟨a, ha⟩ := exists_fieldFrobenius w x
  exact ((hg.conjAut _ s).mem_iff (ha.map i) (ker χ)).trans (h x ha)

/-- In particular one can use the given quotient if the compactification
kernel lies in its kernel. No change in the bound is needed. -/
theorem Fits.extendsOver [IsNormalIntegral Y] [IsLocallyNoetherian Y] [IsOpenImmersion i]
    {N : OpenNormalSubgroup π₁ᵉᵗ(w)} (h : D.Fits N) (hn : N.toSubgroup.index ≤ n)
    (hk : (fundamentalGroupHom i w).toMonoidHom.ker ≤ N.toSubgroup) :
    D.ExtendsOver i n := by
  obtain ⟨χ, he⟩ := EtaleFundamentalGroups.exists_character_descent_of_compactification_kernel
    i w (quotientProj N) (fun _ hg => quotientProj_eq_one_iff.mpr (hk hg))
  rw [Subgroup.index_eq_card] at hn
  refine extendsOver_of_map i hn χ ?_
  rw [he]
  intro E _ _ x g hg
  exact quotientProj_eq_one_iff.trans (h x hg)

end SplittingRule

end AlgebraicGeometry.FiniteEtale
