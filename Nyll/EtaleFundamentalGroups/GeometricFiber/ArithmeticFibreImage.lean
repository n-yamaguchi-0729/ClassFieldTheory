/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopyExactAfterPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.PowerQuotientComparison

/-! # Images of arithmetic and geometric fibres in a smooth proper family

The arithmetic group of a fibre maps onto the total fundamental group
if its field already maps onto the fundamental group of the base. On
the geometric group we identify the image independently of the path.
-/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} {k L : Type u} [Field k] [Field L]

variable [ConnectedSpace S] (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f] (w : Spec (.of k) ⟶ S)
    (q : T ⟶ Spec (.of k)) (i : T ⟶ X) (hi : IsPullback i q f w)
    [IsSepClosed L] (u : Spec (.of L) ⟶ Spec (.of k))
    (y : GeometricPoint (Limits.pullback u q))

include hi in
/-- The image of the geometric subgroup of the arithmetic fibre is the
kernel of the map to the base, after transport along any path. -/
theorem arithmetic_fibre_geometric_range_after_path
    {Λ : Type u} [Field Λ] (z : Spec (.of Λ) ⟶ X)
    (t : fiber ((y.hom ≫ Limits.pullback.snd u q) ≫ i) ≅ fiber z) :
    let j := Limits.pullback.snd u q
    let I := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom i (y.hom ≫ j))
    (I.comp (fundamentalGroupHom j y.hom)).toMonoidHom.range =
      (fundamentalGroupHom f z).toMonoidHom.ker := by
  intro j I
  have hp : IsPullback (j ≫ i) (Limits.pullback.fst u q) f (u ≫ w) :=
    (IsPullback.of_hasPullback u q).flip.paste_horiz hi
  have he := pointedFundamentalGroupHom_range_after_path_of_isPullback f (u ≫ w)
    _ _ hp y.hom ((y.hom ≫ j) ≫ i) (Category.assoc _ _ _).symm z (z ≫ f) rfl t
  rw [← pointedFundamentalGroupHom_comp j i y.hom (y.hom ≫ j) _ rfl rfl] at he
  exact he

include hi in
/-- An arithmetic fibre surjects onto the total group provided the field
point surjects onto the group of the base. -/
theorem fundamentalGroupHom_surjective_of_arithmetic_fibre [GeometricallyConnected q]
    (hw : Function.Surjective
      (fundamentalGroupHom w ((y.hom ≫ Limits.pullback.snd u q) ≫ q))) :
    Function.Surjective (fundamentalGroupHom i (y.hom ≫ Limits.pullback.snd u q)) := by
  let j := Limits.pullback.snd u q
  let a := y.hom ≫ j
  let z := a ≫ i
  let P := fundamentalGroupHom f z
  let I := fundamentalGroupHom i a
  refine surjective_of_comp_surjective_of_ker_le_range I P ?_ ?_
  · have hx : (a ≫ q) ≫ w = z ≫ f := by
      rw [show z = a ≫ i from rfl, Category.assoc a i f, hi.w, Category.assoc]
    have hw' (b : y.source ⟶ S) (hb : (a ≫ q) ≫ w = b) :
        Function.Surjective (pointedFundamentalGroupHom w (a ≫ q) b hb) := by
      subst b
      exact hw
    have he : P.comp I =
        (pointedFundamentalGroupHom w (a ≫ q) (z ≫ f) hx).comp
          (pointedFundamentalGroupHom q a (a ≫ q) rfl) := by
      change (pointedFundamentalGroupHom f z (z ≫ f) rfl).comp
        (pointedFundamentalGroupHom i a z rfl) = _
      rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
      simp only [hi.w]
    rw [he]
    exact (hw' _ hx).comp (fundamentalGroupHom_surjective_of_geometricallyConnected q a)
  · have h := arithmetic_fibre_geometric_range_after_path f w q i hi u y z (Iso.refl _)
    dsimp only at h
    unfold P
    rw [← h]
    rintro _ ⟨x, rfl⟩
    refine ⟨fundamentalGroupHom j y.hom x, ?_⟩
    let g := fundamentalGroupHom j y.hom x
    apply Aut.ext
    change (I g).asIso = ((Iso.refl (fiber z)).conjAut (I g)).asIso
    rw [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

end AlgebraicGeometry.FiniteEtale
