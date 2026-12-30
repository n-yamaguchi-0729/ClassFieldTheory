/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Invariant affine neighbourhoods of fixed points -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} [IsAffine Y] {Ω : Type u} [Field Ω]
    (s : Y ⟶ Y) (x : Spec (.of Ω) ⟶ Y) (hx : x ≫ s = x)

include hx in
/-- The intersection of the translates of an affine neighbourhood is
affine, still contains the fixed point and carries the given action. -/
theorem exists_stable_affine_nhd {n : ℕ} (hn : 0 < n) (hs : End.of s ^ n = 1)
    (U : Y.Opens) (hu : Set.range x ⊆ U) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ V ≤ U ∧ Set.range x ⊆ V ∧
      ∃ b : V.toScheme ⟶ V.toScheme, b ≫ V.ι = V.ι ≫ s := by
  obtain ⟨A, ha, hv, hle⟩ := exists_isAffineOpen_mem_and_subset (hu (Set.mem_range_self default))
  let t (m : ℕ) := (End.of s ^ m).asHom
  have h₀ : t 0 = 𝟙 Y := rfl
  have ht (m : ℕ) : s ≫ t m = t (m + 1) := by unfold t; rw [pow_succ]; rfl
  have htx (m : ℕ) : x ≫ t m = x := by
    induction m with
    | zero => rw [h₀, Category.comp_id]
    | succ m ih => rw [← ht, ← Category.assoc, hx, ih]
  let V : Y.Opens := ⨅ i : Fin n, t i.val ⁻¹ᵁ A
  have hV (y : Y) : y ∈ V ↔ ∀ i : Fin n, t i.val y ∈ A := by
    unfold V
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    rfl
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hVA : V ≤ A := fun y hy ↦ by simpa [h₀] using (hV y).mp hy ⟨0, hn⟩
  refine ⟨V, IsAffineOpen.iInf (fun i : Fin n ↦ ha.preimage (t i.val)),
    hVA.trans hle, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    apply (hV _).mpr
    intro i
    rw [← Scheme.Hom.comp_apply, htx, Subsingleton.elim z default]
    exact hv
  · have h : Set.range (V.ι ≫ s) ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      apply (hV _).mpr
      intro i
      change t i.val (s y.val) ∈ A
      rw [← Scheme.Hom.comp_apply, ht]
      by_cases hlt : i.val + 1 < n
      · exact (hV _).mp y.property ⟨_, hlt⟩
      · rw [show i.val + 1 = n from le_antisymm i.isLt (le_of_not_gt hlt)]
        unfold t
        rw [hs]
        exact hVA y.property
    exact ⟨IsOpenImmersion.lift _ _ h, IsOpenImmersion.lift_fac _ _ _⟩

include hx in
/-- The fixed scheme is nonempty if it contains a geometric point. Over
a finite field it then has a point over some finite extension. -/
theorem exists_finite_fixed_point {k : Type u} [Field k] [Finite k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (hp : s ≫ p = p) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (y : Spec (.of E) ⟶ Y), y ≫ s = y := by
  let g := pullback.lift s (𝟙 Y) (hp.trans (Category.id_comp p).symm)
  let d := pullback.diagonal p
  let Z := pullback g d
  let f : Z ⟶ Y := pullback.fst g d
  let h : Z ⟶ Y := pullback.snd g d
  have h₁ : g ≫ pullback.fst p p = s := pullback.lift_fst _ _ _
  have h₂ : g ≫ pullback.snd p p = 𝟙 Y := pullback.lift_snd _ _ _
  have hd : x ≫ g = x ≫ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, h₁, hx, pullback.diagonal_fst, Category.comp_id, d]
    · simp only [Category.assoc, h₂, Category.comp_id, pullback.diagonal_snd, d]
  have : Nonempty Z := ⟨(pullback.lift x x hd) default⟩
  have hf : f ≫ s = f := by
    have hw : f ≫ g = h ≫ d := pullback.condition
    calc
      f ≫ s = h := by rw [← h₁, ← Category.assoc f, hw]; simp only [Category.assoc,
          pullback.diagonal_fst, Category.comp_id, d]
      _ = f := by
        have he := congrArg (fun u ↦ u ≫ pullback.snd p p) hw
        simpa [d, h₂] using he.symm
  have : LocallyOfFiniteType f := by unfold f d; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Z))
    isClosed_univ.isLocallyClosed
  exact ⟨Z.residueField z, inferInstance, (f ≫ p).finite_residueField_of_closed ⟨z, hz⟩,
    Z.fromSpecResidueField z ≫ f, by rw [Category.assoc, hf]⟩

end AlgebraicGeometry
