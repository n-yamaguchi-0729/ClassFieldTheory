/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.FiniteQuotient
public import Nyll.EtaleFundamentalGroups.Frobenius.OpenCurve
public import Nyll.ProCGroups.Profinite.OpenSubgroups

/-! # Covering data on varieties over a finite field

A point is allowed to be presented over any finite extension of its
residue field. Curves are tested on smooth integral schemes finite over
the variety. Conditions are given on the full absolute Galois groups,
and use all paths, so no base point convention enters the test.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω L E : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] [Field E] [Finite E] {X C : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) {z : Spec (.of Ω) ⟶ X}

/-- Inverse image of an open normal subgroup at a finite-field point. -/
def pointSubgroup (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (x : Spec (.of E) ⟶ X)
    (s : fiber (Spec.algebraMap E (SeparableClosure E) ≫ x) ≅ fiber z) :
    OpenNormalSubgroup Gal(SeparableClosure E/E) :=
  let f := repointedFieldPointGaloisHom E (SeparableClosure E) x z s
  ProCGroups.OpenNormalSubgroup.comap f.toMonoidHom f.continuous N

/-- Inverse image along a morphism with a choice of path. -/
def coverSubgroup (N : OpenNormalSubgroup π₁ᵉᵗ(z)) [IsIntegral C] (i : C ⟶ X)
    (w : Spec (.of L) ⟶ C) (s : fiber (w ≫ i) ≅ fiber z) :
    OpenNormalSubgroup π₁ᵉᵗ(w) :=
  let f := pullbackQuotient (ContinuousMonoidHom.id _) i w s
  ProCGroups.OpenNormalSubgroup.comap f.toMonoidHom f.continuous N

/-- Point subgroups and curve subgroups with their incidence compatibility. -/
structure CoveringDatum where
  /-- The local subgroup at a finite-field-valued point. -/
  point : ∀ {F : Type u} [Field F] [Finite F], (Spec (.of F) ⟶ X) →
    OpenNormalSubgroup Gal(SeparableClosure F/F)
  /-- The subgroup on each smooth curve finite over the given variety. -/
  curve : ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {A : Type u} [Field A] [IsSepClosed A]
    (w : Spec (.of A) ⟶ Y), OpenNormalSubgroup π₁ᵉᵗ(w)
  /-- Compatibility at every point of every test curve. -/
  compat : ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {A : Type u} [Field A] [IsSepClosed A]
    (w : Spec (.of A) ⟶ Y) {F : Type u} [Field F] [Finite F]
    (x : Spec (.of F) ⟶ Y) (s : fiber (Spec.algebraMap F (SeparableClosure F) ≫ x) ≅ fiber w),
    pointSubgroup (curve i w) x s = point (x ≫ i)

variable {p}

/-- The Frobenius condition at a point is a membership test in an
open subgroup of the corresponding absolute Galois group. -/
def splitsAt (N : OpenNormalSubgroup Gal(SeparableClosure E/E)) : Prop :=
  let := Fintype.ofFinite E
  FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E) ∈ N

/-- Equality of the pullbacks identifies splitting for every representative. -/
theorem IsFieldFrobenius.mem_iff_splitsAt {g : π₁ᵉᵗ(z)} {x : Spec (.of E) ⟶ X}
    (hg : IsFieldFrobenius z x g) (N : OpenNormalSubgroup π₁ᵉᵗ(z))
    {M : OpenNormalSubgroup Gal(SeparableClosure E/E)}
    (h : ∀ s, pointSubgroup N x s = M) : g ∈ N ↔ splitsAt M := by
  let := Fintype.ofFinite E
  obtain ⟨s, rfl⟩ := hg.exists_path (SeparableClosure E)
  rw [← h s]
  rfl

/-- Open subgroups are determined, even as ordered subgroups, by
membership of the individual Frobenius elements. -/
theorem openNormal_le_of_frobenius (hd : Dense (fieldFrobeniusElements z))
    {M N : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (h : ∀ g ∈ fieldFrobeniusElements z, g ∈ M → g ∈ N) : M ≤ N := by
  intro g hg
  by_contra hn
  obtain ⟨a, ha, hm, hn'⟩ := hd.exists_mem_open
    (M.toOpenSubgroup.isOpen.inter N.toOpenSubgroup.isClosed.isOpen_compl) ⟨g, hg, hn⟩
  exact hn' (h a ha hm)

/-- A clopen membership test needs only the Frobenius elements. -/
theorem openNormal_eq_of_frobenius (hd : Dense (fieldFrobeniusElements z))
    {M N : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (h : ∀ g ∈ fieldFrobeniusElements z, g ∈ M ↔ g ∈ N) : M = N :=
  le_antisymm (openNormal_le_of_frobenius hd fun a ha ↦ (h a ha).mp)
    (openNormal_le_of_frobenius hd fun a ha ↦ (h a ha).mpr)

namespace CoveringDatum

variable (D : CoveringDatum p) (N : OpenNormalSubgroup π₁ᵉᵗ(z))

/-- The abelian condition is imposed on the curve quotients only. -/
def IsAbelian : Prop :=
  ∀ {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {L : Type u} [Field L] [IsSepClosed L]
    (w : Spec (.of L) ⟶ C), IsMulCommutative (π₁ᵉᵗ(w) ⧸ (D.curve i w).toSubgroup)

/-- The point part of the realization condition. -/
def RealizesPoints : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X)
    (s : fiber (Spec.algebraMap F (SeparableClosure F) ≫ x) ≅ fiber z),
    pointSubgroup N x s = D.point x

/-- Realization on points and on curves by a single global normal subgroup. -/
def Realizes : Prop :=
  D.RealizesPoints N ∧
    ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
      [SmoothOfRelativeDimension 1 (i ≫ p)] {A : Type u} [Field A] [IsSepClosed A]
      (w : Spec (.of A) ⟶ Y) (s : fiber (w ≫ i) ≅ fiber z),
      coverSubgroup N i w s = D.curve i w

/-- On a separated variety, the realization test at all points already
implies the test on every curve. This uses Chebotarev for open curves. -/
theorem realizes_iff_points [IsSeparated p] [QuasiCompact p] :
    D.Realizes N ↔ D.RealizesPoints N := by
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  intro Y _ i _ _ A _ _ w s
  apply openNormal_eq_of_frobenius (dense_fieldFrobeniusElements_curve (i ≫ p) w)
  rintro g ⟨F, _, _, x, hg⟩
  exact (((hg.map i).conjAut z s).mem_iff_splitsAt N (h (x ≫ i))).trans
    (hg.mem_iff_splitsAt (D.curve i w) (D.compat i w x)).symm

omit [Finite k] in
/-- The uniqueness part of Kerz–Schmidt 3.1 whenever Frobenius is dense. -/
theorem unique_of_dense (hd : Dense (fieldFrobeniusElements z))
    {M : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : D.Realizes M) (h' : D.Realizes N) : M = N := by
  apply openNormal_eq_of_frobenius hd
  rintro g ⟨F, _, _, x, hg⟩
  exact (hg.mem_iff_splitsAt M (h.1 x)).trans (hg.mem_iff_splitsAt N (h'.1 x)).symm

end CoveringDatum

end AlgebraicGeometry.FiniteEtale
