/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.DeckAction
public import Nyll.AlgebraicCurves.FiniteFields.TwistedLift
public import Nyll.EtaleFundamentalGroups.Frobenius.Density
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Chebotarev density for smooth open curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open Stacks.Drinfeld

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [IsSeparated p] [QuasiCompact p] [SmoothOfRelativeDimension 1 p]
    (z : Spec (.of Ω) ⟶ X)

omit [IsIntegral X] in
private theorem compPow_deck (W : FiniteEtale X) (d : Aut W) (n : ℕ) :
    compPow d.asIso.hom.left n = (d ^ n).asIso.hom.left := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Aut.mul_asIso, compPow, ih]
    rfl

include p

/-- Prescribe the action at a single element in the fibre of any
connected Galois cover of a smooth curve over a finite field. -/
theorem exists_fieldFrobenius_smul_eq
    (W : FiniteEtale X) [IsGalois W] (w : (fiber z).obj W) (g : π₁ᵉᵗ(z)) :
    ∃ a ∈ fieldFrobeniusElements z, a • w = g • w := by
  obtain ⟨d, hd⟩ := MulAction.exists_smul_eq (Aut W) w (g • w)
  let σ : W.left ≅ W.left :=
    { hom := d.asIso.hom.left
      inv := d.asIso.inv.left
      hom_inv_id := congrArg (fun φ : W ⟶ W ↦ φ.left) d.asIso.hom_inv_id
      inv_hom_id := congrArg (fun φ : W ⟶ W ↦ φ.left) d.asIso.inv_hom_id }
  have hσ : compPow σ.hom (orderOf d) = 𝟙 _ := by
    change compPow d.asIso.hom.left (orderOf d) = _
    rw [compPow_deck, pow_orderOf_eq_one]
    rfl
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : IsFiniteEtale W.hom := W.prop
  have : SmoothOfRelativeDimension 1 (W.hom ≫ p) := smoothOfRelativeDimension_comp 0 1 W.hom p
  have : Smooth (W.hom ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral W.left := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  obtain ⟨E, K, _, _, _, _, _, _, x, v, _, hv, ht⟩ :=
    AlgebraicCurve.exists_frobenius_lift (X := W.left) p W.hom σ
      (MorphismProperty.Over.w d.asIso.hom)
      (orderOf_pos d) hσ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed E
  have : IsSepClosure E K := ⟨inferInstance, inferInstance⟩
  obtain ⟨a, ha, he⟩ := exists_fieldFrobenius_smul_eq_of_lift z x W w d v hv ht
  exact ⟨a, ha.mem, he.trans hd⟩

/-- **Chebotarev density for a smooth open curve.** The point may be defined
over a finite extension of its residue field. This version needs no properness,
geometric connectedness or chosen compactification. -/
theorem dense_fieldFrobeniusElements_curve : Dense (fieldFrobeniusElements z) :=
  dense_fieldFrobeniusElements_of_smul (exists_fieldFrobenius_smul_eq p z)

end AlgebraicGeometry.FiniteEtale
