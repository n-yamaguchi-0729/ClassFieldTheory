/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedVerticalInertia
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalExtension
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertiaFibres
public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaPullback
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Tameness supplies an inertia bound on every test curve in a fibre -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] {D : SplittingRule X}
    {k : Type u} [Field k] [Finite k] {R : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q] [QuasiCompact q]
    (g : X ⟶ R) {B : ℕ} (h : BoundedDatum p D B)
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d] (hg : g ≫ d = q)

include q h in
omit [QuasiCompact q] [IsSeparated q] in
private theorem inertiaBound_contracted {C Z : Scheme.{u}} {E : Type u} [Field E] [Finite E]
    (r : Z ⟶ Spec (.of E)) [IsCurve E r] [SmoothOfRelativeDimension 1 r] [IsProper r]
    (l : C ⟶ Z) [IsOpenImmersion l] [IsCurve E (l ≫ r)] [SmoothOfRelativeDimension 1 (l ≫ r)]
    (i : C ⟶ X) [LocallyOfFiniteType i] (hn : (Set.range i).Subsingleton) (n : ℕ) :
    (D.pull i).InertiaBound l B n := by
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have := Smooth.isNormalIntegral_of_isIntegral r
  have := IsNormalIntegral.isNormal Z
  let c := l ≫ r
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
  obtain ⟨b, _, he⟩ := extend_from_vertical_curve r (x ≫ q) l a
  let t := specULiftZIsTerminal.from (Spec (.of E))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  let m := (exists_curveModel (r ≫ t) (IsCurve.topologicalKrullDim_eq_one (f := r))).some
  let z := C.genericExtensionMorphism (SeparableClosure C.functionField)
  obtain ⟨N, hN, hB⟩ := h.bounded_test m (b ≫ x) (z ≫ l)
  rw [← ha, ← he, Category.assoc, ← SplittingRule.pull_comp]
  exact hN.inertiaBound_on_open (D.pull (b ≫ x)) hB n

include h hg in
/-- Transfer from the normalizations of the vertical curves; neither
the original constant field nor separability of the curve map is required. -/
theorem BoundedDatum.inertiaFibres_of_tame [JacobsonSpace R] [LocallyOfFiniteType g]
    (ht : TameDatumOver q g D) :
    InertiaFibres D g B (ordCompl[ringChar k] B.factorial) := by
  intro E _ _ C Z r _ _ _ l _ _ _ i _ hv
  let c := l ≫ r
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal C
  by_cases hn : (Set.range i).Subsingleton
  · exact inertiaBound_contracted q h r l i hn _
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace c
  have hd := IsCurve.topologicalKrullDim_eq_one (f := c)
  have := LocallyOfFiniteType.isLocallyNoetherian c
  have : QuasiCompact c := (inferInstance : IsCurve E (l ≫ r)).toIsVariety.toQuasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian C := ⟨⟩
  have := i.locallyQuasiFinite_of_nonconstant_curve hd.le hn
  have : QuasiCompact i := inferInstance
  obtain ⟨A, j, hj⟩ := Wiesend.exists_normalized_closure q i hd
  have : LocallyOfFiniteType (j ≫ A.inclusion) := by rw [hj]; infer_instance
  have := locallyOfFiniteType_of_comp j A.inclusion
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
  obtain ⟨Y, _, s, _, u, _, hu⟩ := h.inertia_on_normalization q g d hg ht A hv'
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have := Smooth.isNormalIntegral_of_isIntegral r
  have := IsNormalIntegral.isNormal Z
  obtain ⟨f, _, hf⟩ := extend_from_vertical_curve r s l (j ≫ u)
  rw [← hj, ← SplittingRule.pull_comp]
  exact hu.pull j l f hf

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
