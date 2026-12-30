/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedSupports
public import Nyll.SchemeTheory.Nisnevich.Punctures
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # Integral charts and punctured neighbourhoods in codimension one -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Limits TopologicalSpace Order

variable {X Y : Scheme.{u}}

/-- An étale chart over a normal locally Noetherian scheme can be shrunk
at any given point to an integral open neighbourhood. -/
theorem exists_integral_open [IsLocallyNoetherian X] [IsNormal X]
    (f : Y ⟶ X) [Etale f] {y : Y} {D : Y.Opens} (hy : y ∈ D) :
    ∃ E : Y.Opens, y ∈ E ∧ E ≤ D ∧ IsIntegral E.toScheme := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨ι, Z, _, hZ, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal Y).mp (isNormal_of_etale f)
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk Z).surjective (e.hom y)
  let j := Sigma.ι Z i ≫ e.inv
  have h : y ∈ j.opensRange := by
    refine ⟨z, ?_⟩
    have he : Sigma.ι Z i z = e.hom y := (sigmaMk_mk Z i z).symm.trans hz
    change e.inv (Sigma.ι Z i z) = y
    rw [he]
    exact Scheme.hom_inv_apply e y
  have := hZ i
  have : IsIntegral j.opensRange.toScheme := IsIntegral.of_isIso j.isoOpensRange.hom
  let E := D ⊓ j.opensRange
  have : Nonempty E.toScheme := ⟨⟨y, hy, h⟩⟩
  exact ⟨E, ⟨hy, h⟩, inf_le_left, isIntegral_of_isOpenImmersion
    (Y.homOfLE (inf_le_right : E ≤ j.opensRange))⟩

variable [IsIntegral X] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem generic_mem_awayPoint : genericPoint X ∈ awayPoint x := by
  rw [mem_awayPoint]
  intro h
  have he : x = genericPoint X :=
    (h.antisymm ((genericPoint_spec X).specializes trivial)).eq
  have h₁ : coheight x = 1 := coheight_eq_one_of_isDiscreteValuationRing
  have h₀ : coheight x = 0 :=
    coheight_eq_zero.mpr fun y _ => he ▸ (genericPoint_spec X).specializes trivial
  exact one_ne_zero (h₁.symm.trans h₀)

/-- Given an open containing the generic point, a small enough punctured
neighbourhood of a codimension-one point is contained in that open. -/
theorem exists_near_puncture [NoetherianSpace X] (D : X.Opens) (hd : genericPoint X ∈ D) :
    ∃ E : X.Opens, x ∈ E ∧ E ⊓ awayPoint x ≤ D := by
  let V := awayPoint x
  have : NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hn : ∀ z ∈ ((V.ι ⁻¹ᵁ D : V.toScheme.Opens) : Set V.toScheme)ᶜ, ¬ V.ι z ⤳ x := by
    intro z hz h
    have hx : x < V.ι z := ⟨h, (mem_awayPoint x z.val).mp z.property⟩
    have hz' : V.ι z < genericPoint X :=
      ⟨(genericPoint_spec X).specializes trivial, fun e => hz (e.mem_open D.isOpen hd)⟩
    have h₁ : coheight x = 1 := coheight_eq_one_of_isDiscreteValuationRing
    have h₂ := (coheight_add_one_le hx).trans h₁.le
    have h₃ := (add_le_add_left (coheight_add_one_le hz') 1).trans h₂
    have h₄ : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left (le_add_self : 1 ≤
      coheight (genericPoint X) + 1) 1).trans h₃
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) h₄
  obtain ⟨E, he, hE⟩ := exists_open_avoiding_image V.ι (V.ι ⁻¹ᵁ D).isOpen.isClosed_compl x hn
  refine ⟨E, he, fun z hz => ?_⟩
  by_contra h
  exact hE ⟨z, hz.2⟩ h hz.1

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
