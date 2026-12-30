/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowCharacters
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SingularIncidence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveChain
import Nyll.SchemeTheory.Cycles.Zero.Support

/-! # Integral characters are detected at a single closed point -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "cl" => IntegerChowZero.classOf p

section Integral

variable [IsIntegral X] (g : IntegerChowZero p →+ ℤ)

/-- A horizontal branch through each point suffices, without any
regularity hypothesis and even when no rational lift is available. -/
theorem intHom_zero_horizontal [IsDominant p] : g = 0 := by
  have := p.arithmetic_jacobson
  apply IntegerChowZero.hom_ext p
  intro x
  obtain ⟨C, y, hy, hn⟩ := exists_horizontal_branch p x
  have he : C.inclusion.onClosedPoints y = x := Subtype.ext hy
  rw [← he]
  have : Finite (IntegerChowZero (C.inclusion ≫ p)) :=
    finite_chow_horizontal C.base C.dimension_normalized.le hn
  exact (intHom_push_point_iff p C.inclusion g y).mp (intHom_zero_of_finite _ _)

theorem intHom_zero_vertical {k : Type u} [Field k] [Finite k] (c : X ⟶ Spec (.of k))
    [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]
    (x : closedPoints X) (hx : g (cl (ZeroCycle.point x)) = 0) : g = 0 := by
  have := p.arithmetic_jacobson
  let Q := fun a : closedPoints X => g (cl (ZeroCycle.point a)) = 0
  have h (y : closedPoints X) : Q x ↔ Q y := by
    clear hx
    induction Wiesend.closedCurve_chain c x y with
    | rel a b hab =>
      obtain ⟨C, u, v, rfl, rfl⟩ := hab
      let F := g.comp (IntegerChowZero.push (C.inclusion ≫ p) p C.inclusion rfl)
      have hs (s : closedPoints C.normalized) (hs : Q (C.inclusion.onClosedPoints s)) :
          F = 0 := intHom_zero_of_smooth_point (C.inclusion ≫ p) C.base F s
        ((intHom_push_point_iff p C.inclusion g s).mpr hs)
      exact ⟨fun hu => (intHom_push_point_iff p C.inclusion g v).mp
        (DFunLike.congr_fun (hs u hu) _),
        fun hv => (intHom_push_point_iff p C.inclusion g u).mp (DFunLike.congr_fun (hs v hv) _)⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ hab hbc => exact hab.trans hbc
  exact IntegerChowZero.hom_ext p fun y => (h y).mp hx

theorem intHom_zero_integral (x : closedPoints X) (hx : g (cl (ZeroCycle.point x)) = 0) :
    g = 0 := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
    let r := specULiftZIsTerminal.from (Spec (.of k))
    have : IsSeparated (c ≫ r) := he.symm ▸ (inferInstance : IsSeparated p)
    have : QuasiCompact (c ≫ r) := he.symm ▸ (inferInstance : QuasiCompact p)
    have : LocallyOfFiniteType (c ≫ r) := he.symm ▸ (inferInstance : LocallyOfFiniteType p)
    have := IsSeparated.of_comp c r
    have := QuasiCompact.of_comp c r
    have := locallyOfFiniteType_of_comp c r
    exact intHom_zero_vertical p g c x hx
  · have := dominant_of_nonclosed_integer_image p _ hc
    exact intHom_zero_horizontal p g

end Integral

/-- An integral character on a connected arithmetic scheme cannot vanish
at just some of its closed points. -/
theorem intHom_zero_of_point [PreconnectedSpace X] (g : IntegerChowZero p →+ ℤ)
    (x : closedPoints X) (hx : g (cl (ZeroCycle.point x)) = 0) : g = 0 := by
  have := p.arithmetic_noetherian
  have := p.arithmetic_jacobson
  apply IntegerChowZero.hom_ext p
  intro y
  refine closedPoints_induction_of_preconnected
    (P := fun a => g (cl (ZeroCycle.point a)) = 0) x hx ?_ y
  intro W hW a b ha hb h
  let V := Scheme.IdealSheafData.vanishingIdeal
    (⟨W, isClosed_of_mem_irreducibleComponents W hW⟩ : Closeds X)
  have : IsIntegral V.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨Subtype.irreducibleSpace hW.1, Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _⟩
  let i := V.subschemeι
  let F := g.comp (IntegerChowZero.push (i ≫ p) p i rfl)
  obtain ⟨u, hu⟩ := ZeroCycle.exists_push_point_of_mem_range i a ⟨⟨a.val, ha⟩, rfl⟩
  obtain ⟨v, hv⟩ := ZeroCycle.exists_push_point_of_mem_range i b ⟨⟨b.val, hb⟩, rfl⟩
  have he : F = 0 := intHom_zero_integral (i ≫ p) F u (by
    rw [AddMonoidHom.comp_apply, IntegerChowZero.push_classOf, hu]
    exact h)
  rw [← hv, ← IntegerChowZero.push_classOf (i ≫ p) p i rfl]
  exact DFunLike.congr_fun he _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
