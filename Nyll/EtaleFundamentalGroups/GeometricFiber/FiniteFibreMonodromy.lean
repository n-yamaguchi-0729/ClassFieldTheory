/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopyExactAfterPath
public import Nyll.ProCGroups.Abelian.FiniteRelativeQuotient

/-! # A common monodromy representation on bounded abelian quotients of fibres

A single Galois cover of the total space determines a finite quotient of
the base. On each geometric fibre where the cover trivializes abelian
quotients of exponent dividing `n`, the abelianization modulo `n` identifies
with one fixed finite group on which that base quotient acts.
-/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace S]
    {Λ : Type u} [Field Λ] [IsSepClosed Λ]

/-- The action of the base quotient for the total cover computes
conjugation on every geometric fibre satisfying the trivialization criterion. -/
theorem exists_abelianModPower_equiv_of_fibre
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) (b : Spec (.of Λ) ⟶ S)
    (V : FiniteEtale X) [IsGalois V] (v : (fiber (b ≫ s)).obj V)
    {k : Type u} [Field k] [IsSepClosed k]
    (w : Spec (.of k) ⟶ S) (q : Y ⟶ Spec (.of k)) (j : Y ⟶ X)
    (hj : IsPullback j q f w) (n : ℕ) (h : ((pullback j).obj V).TrivializesAbelianQuotients n)
    (y : GeometricPoint Y) (x : y.source ⟶ X) (hx : y.hom ≫ j = x)
    (t : fiber x ≅ fiber (b ≫ s)) :
    let p := pointedFundamentalGroupHom f (b ≫ s) b (by rw [Category.assoc, hs, Category.comp_id])
    let U := galoisPointStabilizer V (b ≫ s) v
    let δ := relativeBaseQuotient p U (fundamentalGroupHom s b)
    let ρ := quotientConjugationAbelianModPower (relativeKernelImage p U) n
    let a := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (pointedFundamentalGroupHom j y.hom x hx)
    ∃ e : abelianModPower π₁ᵉᵗ(y.hom) n ≃* abelianModPower (relativeKernelImage p U) n,
      ∀ (g : π₁ᵉᵗ(b ≫ s)) (u u' : π₁ᵉᵗ(y.hom)), a u' = g * a u * g⁻¹ →
        e (abelianModPowerMk _ n u') = ρ (δ (p g)) (e (abelianModPowerMk _ n u)) := by
  intro p U δ ρ a
  have : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace _ _ _ hj
  have hp : Function.RightInverse (fundamentalGroupHom s b) p :=
    pointedFundamentalGroupHom_rightInverse f s hs b
  refine exists_abelianModPower_equiv_relativeKernelImage p U (fundamentalGroupHom s b)
    hp n a ?_ ?_
  · exact pointedFundamentalGroupHom_range_after_path_of_isPullback f w q j hj y.hom x hx
      (b ≫ s) b (by rw [Category.assoc, hs, Category.comp_id]) t
  · exact TrivializesAbelianQuotients.abelianModPowerMk_eq_one_after_path V (b ≫ s) v j
      h y x hx t

end AlgebraicGeometry.FiniteEtale
