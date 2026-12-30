/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.TameReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.WildMonodromy

/-! # Geometric and arithmetic wild inertia tests on a single curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian EtaleFundamentalGroups

namespace CurveModel

variable {T R : Scheme.{u}} [IsIntegral T] (m : CurveModel T) (g : T ⟶ R)

/-- The function field in the coordinates of this model. -/
def modelField : Type u := by
  cases m with
  | vertical v c => exact ↥T.functionField
  | horizontal K j => exact K

instance : Field m.modelField := by
  cases m with
  | vertical v c => exact inferInstanceAs (Field T.functionField)
  | horizontal K j => exact inferInstanceAs (Field K)

/-- Geometric generic point with the chosen separable closure. -/
def generic : Spec (.of (SeparableClosure m.modelField)) ⟶ T := by
  cases m with
  | vertical v c => exact T.genericExtensionMorphism (SeparableClosure T.functionField)
  | horizontal K j => exact ξ K (SeparableClosure K) ≫ Arithmetic.genericSource K j

local notation "Π" => π₁ᵉᵗ(m.generic)
local notation "B" => TopologicalAbelianization Π

/-- Wild inertia acts trivially at a given geometric fibre point
with stabilizer H. This definition applies to nonabelian covers. -/
def TameStabilizer : Subgroup Π → Prop := by
  cases m with
  | vertical v c =>
    exact fun H => ∀ γ, IsWildLoop c γ → γ ∈ H
  | horizontal K j =>
    exact fun H => ∀ v, Arithmetic.HasCentre K j g v →
      Arithmetic.TameAt K v (H.comap
        (fieldSourceAbsoluteGaloisHom K (SeparableClosure K)
          (Arithmetic.genericSource K j)).toMonoidHom)

theorem tameStabilizer_mono {H J : Subgroup Π} (hle : H ≤ J)
    (ht : m.TameStabilizer g H) : m.TameStabilizer g J := by
  cases m with
  | vertical v c => exact fun γ hγ => hle (ht γ hγ)
  | horizontal K j =>
    exact fun v hv => Arithmetic.TameAt.mono K v (ht v hv) (Subgroup.comap_mono hle)

/-- Wild inertia in the fundamental group and principal units in the
class group give the same tests of every open abelian quotient. -/
theorem tameStabilizer_iff (A : Subgroup B) (ho : IsOpen (A : Set B)) :
    m.TameStabilizer g (A.comap (TopologicalAbelianization.mk _)) ↔
      m.principal g ≤ A.toAddSubgroup.comap (m.reciprocity m.generic) := by
  cases m with
  | horizontal K j => exact (Arithmetic.relativeUnits_le_iff_tame K j g A ho).symm
  | vertical v c =>
    let y := T.genericExtensionMorphism (SeparableClosure T.functionField)
    change (∀ γ, IsWildLoop c γ → TopologicalAbelianization.mk _ γ ∈ A) ↔
      curveWild c ≤ A.toAddSubgroup.comap (curveArtin c y)
    constructor
    · intro h a ha
      obtain ⟨γ, hγ, he⟩ := (wildLoop_image_iff c _).mpr ⟨a, ha, rfl⟩
      change (curveArtin c y a).toMul ∈ A
      rw [← he]
      exact h γ hγ
    · intro h γ hγ
      obtain ⟨a, ha, he⟩ := (wildLoop_image_iff c _).mp ⟨γ, hγ, rfl⟩
      rw [← he]
      exact h ha

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
