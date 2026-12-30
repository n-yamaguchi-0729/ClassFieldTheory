/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MovingCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.InertCurve
public import Nyll.EtaleFundamentalGroups.CoveringData.InertDescent

/-! # Testing covering data on a nonempty open -/

public section

universe u

open CategoryTheory TopologicalSpace HigherDimensionalClassFieldTheory.Wiesend
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum

variable {k E Ω : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsSeparated p]
    (D : CoveringDatum p) {z : Spec (.of Ω) ⟶ X}
    (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (hd : 0 < topologicalKrullDim X)

local notation "G" => π₁ᵉᵗ(z) ⧸ (N : Subgroup π₁ᵉᵗ(z))
local notation "Fr" K:max => FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)

include hd in
/-- Compatibility at points related by a finite extension follows
from an incidence on a normalized curve with no residue extension. -/
theorem splitsAt_extension (x : Spec (.of E) ⟶ X)
    (F : Type u) [Field F] [Finite F] [Algebra E F] :
    let := Fintype.ofFinite E
    splitsAt (D.point (Spec.algebraMap E F ≫ x)) ↔ Fr E ^ Module.finrank E F ∈ D.point x := by
  obtain ⟨C, y, rfl⟩ := exists_incident_curve p hd x
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  exact D.splits_extension C.inclusion w y F

include hd in
/-- A global trivializing quotient kills each point subgroup quotient. -/
theorem point_pow_mem (h : D.TrivializedBy N) (x : Spec (.of E) ⟶ X) :
    let := Fintype.ofFinite E
    Fr E ^ Nat.card G ∈ D.point x := by
  intro fin
  obtain ⟨C, y, rfl⟩ := exists_incident_curve p hd x
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  let a := (nonempty_fiber_iso (Spec.algebraMap E (SeparableClosure E) ≫ y) w).some
  rw [← D.compat C.inclusion w y a]
  let u := repointedFieldPointGaloisHom E (SeparableClosure E) y w a
  change u (Fr E ^ Nat.card G) ∈ D.curve C.inclusion w
  rw [map_pow]
  apply h C.inclusion w s
  change s.conjAut (fundamentalGroupHom C.inclusion w (u (Fr E) ^ Nat.card G)) ∈ N
  rw [map_pow, map_pow]
  exact pow_card_mem_openNormal N _

omit [Smooth p] [QuasiCompact p] [IsSeparated p] in
/-- On a normalized curve, splitting in a fixed finite cover and in the
given curve datum can be tested simultaneously in any nonempty open. -/
private theorem move_on_curve (C : ClosedCurve p) (U : X.Opens)
    (hu : (C.inclusion ⁻¹' U).Nonempty)
    (y : Spec (.of E) ⟶ C.normalized) {g : π₁ᵉᵗ(z)}
    (hg : IsFieldFrobenius z (y ≫ C.inclusion) g) :
    ∃ (F : Type u) (_ : Field F) (_ : Finite F) (b : Spec (.of F) ⟶ X) (a : π₁ᵉᵗ(z)),
      Set.range b ⊆ U ∧ IsFieldFrobenius z b a ∧ (g ∈ N ↔ a ∈ N) ∧
        (splitsAt (D.point (y ≫ C.inclusion)) ↔ splitsAt (D.point b)) := by
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  have : Smooth C.base := SmoothOfRelativeDimension.smooth 1 _
  let V := C.inclusion ⁻¹ᵁ U
  have : Nonempty V.toScheme := hu.to_subtype
  have := isIntegral_of_isOpenImmersion V.ι
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  let A := coverSubgroup N C.inclusion w s
  let B := D.curve C.inclusion w
  let M := A ⊓ B
  obtain ⟨c, hc⟩ := exists_fieldFrobenius w y
  obtain ⟨_, _, ht⟩ :=
    representatives_in_open C.base (quotientProj M) (quotientProj_surjective M) V.ι
  obtain ⟨F, _, _, b, d, hb, hd', he⟩ := ht (quotientProj M c)
  refine ⟨F, inferInstance, inferInstance, b ≫ C.inclusion, _,
    ?_, (hd'.map C.inclusion).conjAut z s, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨v, _, hv⟩ := hb (Set.mem_range_self a)
    change C.inclusion (b a) ∈ U
    rw [← hv]
    exact v.property
  · exact (hg.mem_iff ((hc.map C.inclusion).conjAut z s) N).trans
      (mem_iff_of_quotient_eq (M := A) inf_le_left he.symm)
  · exact ((hc.mem_iff_splitsAt B (D.compat C.inclusion w y)).symm.trans
      (mem_iff_of_quotient_eq (M := B) inf_le_right he.symm)).trans
      (hd'.mem_iff_splitsAt B (D.compat C.inclusion w b))

include hd in
/-- A splitting comparison can be moved into a prescribed open.
The modulus for the residue extension depends on the original point;
no uniform bound on the datum is needed. -/
theorem exists_same_splitting_in_open (U : X.Opens) (hu : (U : Set X).Nonempty)
    (x : Spec (.of E) ⟶ X) {g : π₁ᵉᵗ(z)} (hg : IsFieldFrobenius z x g) :
    ∃ (F : Type u) (_ : Field F) (_ : Finite F) (b : Spec (.of F) ⟶ X) (a : π₁ᵉᵗ(z)),
      Set.range b ⊆ U ∧ IsFieldFrobenius z b a ∧ (g ∈ N ↔ a ∈ N) ∧
        (splitsAt (D.point x) ↔ splitsAt (D.point b)) := by
  let P := Gal(SeparableClosure E/E) ⧸ (D.point x).toSubgroup
  obtain ⟨C, F, _, _, _, y, hv, hy, hc⟩ := exists_incident_meeting p hd U hu x
    (Nat.card G * Nat.card P) (Nat.mul_pos Nat.card_pos Nat.card_pos)
  obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨a, ha⟩ := exists_fieldFrobenius z (y ≫ C.inclusion)
  obtain ⟨L, _, _, b, t, hb, ht, he, he'⟩ := D.move_on_curve N C U hv y ha
  rw [hy] at ha he'
  refine ⟨L, inferInstance, inferInstance, b, t, hb, ht,
    (hg.mem_iff_extension (le_refl N) ha hc₁).trans he, Iff.trans ?_ he'⟩
  let := Fintype.ofFinite E
  exact ((D.splitsAt_extension hd x F).trans (pow_mem_iff_of_coprime (D.point x).toSubgroup
    (pow_card_mem_openNormal (D.point x) (Fr E)) hc₂)).symm

end AlgebraicGeometry.FiniteEtale.CoveringDatum
