/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplittingOpen

/-! # Kerz–Schmidt 3.1 for smooth varieties over finite fields -/

public section

universe u

open CategoryTheory TopologicalSpace HigherDimensionalClassFieldTheory.Wiesend

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p]
    [QuasiCompact p] [IsSeparated p] (D : CoveringDatum p) {z : Spec (.of Ω) ⟶ X}
    (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (hd : 0 < topologicalKrullDim X)

include hd

/-- Splitting of all field-valued points determines the actual point
and curve subgroups. The field need not be the residue field. -/
theorem realizes_of_splitting
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → (g ∈ N ↔ splitsAt (D.point x))) :
    D.Realizes N := by
  apply (D.realizes_iff_points N).mpr
  intro F _ _ x
  obtain ⟨C, y, rfl⟩ := exists_incident_curve p hd x
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  apply D.point_of_curve C.inclusion w s _ y
  apply openNormal_eq_of_frobenius (dense_fieldFrobeniusElements_curve C.base w)
  rintro g ⟨E, _, _, a, hg⟩
  exact (h _ ((hg.map C.inclusion).conjAut z s)).trans
    (hg.mem_iff_splitsAt _ (D.compat C.inclusion w a)).symm

/-- Agreement of splitting on one nonempty open suffices for realization. -/
theorem realizes_of_open_splitting (U : X.Opens) (hu : (U : Set X).Nonempty)
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      Set.range x ⊆ U → IsFieldFrobenius z x g → (g ∈ N ↔ splitsAt (D.point x))) :
    D.Realizes N := by
  apply D.realizes_of_splitting N hd
  intro F _ _ x g hg
  obtain ⟨_, _, _, y, _, hy, ha, he, he'⟩ := D.exists_same_splitting_in_open N hd U hu x hg
  exact (he.trans (h y hy ha)).trans he'.symm

/-- The corresponding one-sided criterion for a trivializing cover. -/
theorem trivializedBy_of_open_splitting (U : X.Opens) (hu : (U : Set X).Nonempty)
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      Set.range x ⊆ U → IsFieldFrobenius z x g → g ∈ N → splitsAt (D.point x)) :
    D.TrivializedBy N := by
  apply D.trivializedBy_of_splitting
  intro F _ _ x g hg hn
  obtain ⟨_, _, _, y, _, hy, ha, he, he'⟩ := D.exists_same_splitting_in_open N hd U hu x hg
  exact he'.mpr (h y hy ha (he.mp hn))

/-- Kerz–Schmidt 3.1, including uniqueness. -/
theorem existsUnique_of_open_points (U : X.Opens) (hu : (U : Set X).Nonempty)
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
      Set.range x ⊆ U → ∀ s, pointSubgroup N x s = D.point x) :
    ∃! M : OpenNormalSubgroup π₁ᵉᵗ(z), D.Realizes M := by
  have he := D.realizes_of_open_splitting N hd U hu
    (by intro F _ _ x g hx hg; exact hg.mem_iff_splitsAt N (h x hx))
  exact ⟨N, he, fun _ hm ↦ D.unique_of_dense N (dense_fieldFrobeniusElements_smooth p z) hm he⟩

end AlgebraicGeometry.FiniteEtale.CoveringDatum
