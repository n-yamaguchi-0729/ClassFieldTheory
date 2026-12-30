/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataLabelTransfer
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataVerticalUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalDetection
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Normalized closed curves detect unramified labels on all vertical tests -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {R C : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : AbelianDatum p D)

include h in
omit [QuasiCompact q] [IsSeparated q] in
private theorem unramifiedLabel_contracted
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ q = c)
    (hn : (Set.range i).Subsingleton) : UnramifiedLabel c (D.pull i) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
    isClosed_univ.isLocallyClosed
  have hc : IsClosed ({i (genericPoint C)} : Set X) := by
    rw [hn (Set.mem_range_self (genericPoint C)) (Set.mem_range_self y)]
    exact mem_closedPoints_iff.mp (i.closedPoints_subset_preimage_closedPoints hy)
  let x := X.fromSpecResidueField (i (genericPoint C))
  have : IsClosedImmersion x := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : Finite (IsLocalRing.ResidueField (X.presheaf.stalk (i (genericPoint C)))) :=
    q.finite_residueField_of_closed ⟨_, hc⟩
  obtain ⟨a, (ha : a ≫ x = i)⟩ := i.exists_factor_residue_of_closed_generic hc
  have : IsFinite (x ≫ q) := ZeroCycle.isFinite_fieldPoint (𝟙 _) _
  obtain ⟨Y, d, j, _, _, _, _, hj, ext⟩ := exists_smooth_curve_completion c
  obtain ⟨b, hb, he⟩ := ext (x ≫ q) a (by rw [← Category.assoc, ha, hi])
  have : LocallyOfFiniteType (b ≫ x ≫ q) := by rw [hb]; infer_instance
  have : QuasiCompact ((b ≫ x) ≫ q) := by rw [Category.assoc, hb]; infer_instance
  have := locallyOfFiniteType_of_comp b (x ≫ q)
  have := QuasiCompact.of_comp (b ≫ x) q
  obtain ⟨L⟩ := h.vertical_label d (b ≫ x)
  have H : D.pull i = (D.pull (b ≫ x)).pull j := by
    rw [SplittingRule.pull_comp, ← Category.assoc, he, ha]
  rw [H]
  refine ⟨L.pull c j hj, ?_⟩
  rw [← curvePush_completion_ker c d j hj]
  exact fun a ha => show L.label (curvePush c d j hj a) = 0 by
    rw [AddMonoidHom.mem_ker.mp ha, map_zero]

include h in
theorem AbelianDatum.unramified_of_normalizations (g : X ⟶ R)
    [JacobsonSpace R] [LocallyOfFiniteType g]
    (H : ∀ C : Wiesend.ClosedCurve q, (Set.range (C.inclusion ≫ g)).Subsingleton →
      UnramifiedLabel C.base (D.pull C.inclusion)) :
    UnramifiedFibres D g := by
  intro E _ _ C d _ _ i _ hv
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace d
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have := Smooth.isNormalIntegral_of_isIntegral d
  have := IsNormalIntegral.isNormal C
  let c := i ≫ q
  have hi : i ≫ q = c := rfl
  let t := specULiftZIsTerminal.from (Spec (.of k))
  let u := specULiftZIsTerminal.from (Spec (.of E))
  have : IsFinite u := isFinite_fieldPoint (𝟙 _) u
  have : QuasiCompact (c ≫ t) := by
    rw [specULiftZIsTerminal.hom_ext (c ≫ t) (d ≫ u)]; infer_instance
  have : IsSeparated (c ≫ t) := by
    rw [specULiftZIsTerminal.hom_ext (c ≫ t) (d ≫ u)]; infer_instance
  have := QuasiCompact.of_comp c t
  have := IsSeparated.of_comp c t
  have hd := (inferInstance : IsCurve E d).topologicalKrullDim_eq_one
  have : IsCurve k c := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hd }
  have : SmoothOfRelativeDimension 1 c := smooth_curve_of_normal (k := k) c hd
  apply UnramifiedLabel.change d c
  by_cases hn : (Set.range i).Subsingleton
  · exact unramifiedLabel_contracted q h c i hi hn
  have := LocallyOfFiniteType.isLocallyNoetherian c
  have := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian C := ⟨⟩
  have := i.locallyQuasiFinite_of_nonconstant_curve hd.le hn
  have : QuasiCompact (i ≫ q) := by rw [hi]; infer_instance
  have : QuasiCompact i := QuasiCompact.of_comp i q
  obtain ⟨A, j, hj⟩ := Wiesend.exists_normalized_closure q i hd
  have : LocallyOfFiniteType (j ≫ A.inclusion) := by rw [hj]; infer_instance
  have := locallyOfFiniteType_of_comp j A.inclusion
  have hb : j ≫ A.base = c := by
    rw [← A.inclusion_base, ← Category.assoc, hj, hi]
  have : IsDominant j := by
    apply j.isDominant_of_nonconstant_to_curve
      (inferInstance : IsCurve k A.base).topologicalKrullDim_eq_one.le
    intro ht
    apply hn
    rw [← hj]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact congrArg A.inclusion (ht (Set.mem_range_self x) (Set.mem_range_self y))
  have hv' : (Set.range (A.inclusion ≫ g)).Subsingleton := by
    apply j.subsingleton_range_of_dominant
    rwa [← Category.assoc, hj]
  rw [← hj, ← SplittingRule.pull_comp]
  exact (H A hv').pull c j hb

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
