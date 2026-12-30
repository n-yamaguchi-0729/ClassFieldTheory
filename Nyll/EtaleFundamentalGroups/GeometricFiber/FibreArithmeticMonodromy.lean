/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiberPathNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-! # Arithmetic labels of a fibre and conjugation on its geometric group -/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω]
    {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]

/-- In a commutative square from a scheme over a field to a family, a
path on the total space gives one path on the base compatible with all
elements of the arithmetic fundamental group. -/
theorem exists_base_path_of_arithmetic_square [IsSepClosed L]
    (f : X ⟶ S) (w : Spec (.of k) ⟶ S) (p : T ⟶ Spec (.of k)) (i : T ⟶ X)
    (hi : i ≫ f = p ≫ w)
    (y : Spec (.of Ω) ⟶ T) (z : Spec (.of Λ) ⟶ X) (b : Spec (.of Λ) ⟶ S)
    (hb : z ≫ f = b) (t : fiber (y ≫ i) ≅ fiber z) :
    ∃ r : fiber (ξ k L ≫ w) ≅ fiber b, ∀ g : π₁ᵉᵗ(y),
      pointedFundamentalGroupHom f z b hb (t.conjAut (fundamentalGroupHom i y g)) =
        r.conjAut (fieldSourceAbsoluteGaloisHom k L w
          (arithmeticFundamentalGroupHom k L p y g)) := by
  let q := (nonempty_fiber_iso (y ≫ p) (ξ k L)).some
  let d := fiberIsoPushAlong w (y ≫ p) (ξ k L) q
  have hx : (y ≫ i) ≫ f = (y ≫ p) ≫ w := by rw [Category.assoc, hi, Category.assoc]
  let t' := pointedFiberPathMap f (y ≫ i) z ((y ≫ p) ≫ w) b hx hb t
  refine ⟨d.symm ≪≫ t', fun g ↦ ?_⟩
  have hfield : suppliedGaloisEquivFundamentalGroup k L (arithmeticFundamentalGroupHom k L p y g) =
      q.conjAut (fundamentalGroupHom p y g) :=
    (suppliedGaloisEquivFundamentalGroup k L).apply_symm_apply _
  have hsource : fieldSourceAbsoluteGaloisHom k L w (arithmeticFundamentalGroupHom k L p y g) =
      d.conjAut (fundamentalGroupHom w (y ≫ p) (fundamentalGroupHom p y g)) := by
    change fundamentalGroupHom w (ξ k L) (suppliedGaloisEquivFundamentalGroup k L _) = _
    rw [hfield]
    exact (fundamentalGroupHom_conjAut w (y ≫ p) (ξ k L) q _).symm
  rw [hsource, ← Iso.trans_conjAut, Iso.self_symm_id_assoc,
    pointedFundamentalGroupHom_conjAut_pointedFiberPathMap f (y ≫ i) z ((y ≫ p) ≫ w) b hx hb t]
  apply congrArg t'.conjAut
  change ((pointedFundamentalGroupHom f (y ≫ i) ((y ≫ p) ≫ w) hx).comp
      (pointedFundamentalGroupHom i y (y ≫ i) rfl)) g =
    ((pointedFundamentalGroupHom w (y ≫ p) ((y ≫ p) ≫ w) rfl).comp
      (pointedFundamentalGroupHom p y (y ≫ p) rfl)) g
  rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
  simp only [hi]

/-- Lift an absolute Galois element and simultaneously represent the
conjugate of a geometric element by an actual geometric element. -/
theorem exists_geometricAbelianGaloisAction_lift
    [CompactSpace T] [QuasiSeparatedSpace T] (p : T ⟶ Spec (.of k))
    [ConnectedSpace ↥(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) p)]
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) p)
    (σ : Gal(L/k)) (a : π₁ᵉᵗ(y)) :
    let j := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) p
    ∃ (g : π₁ᵉᵗ(y ≫ j)) (a' : π₁ᵉᵗ(y)),
      arithmeticFundamentalGroupHom k L p (y ≫ j) g = σ ∧
      fundamentalGroupHom j y a' = g * fundamentalGroupHom j y a * g⁻¹ ∧
      geometricAbelianGaloisAction k L T p y σ (TopologicalAbelianization.mk _ a) =
        TopologicalAbelianization.mk _ a' := by
  intro j
  let α := arithmeticFundamentalGroupHom k L p (y ≫ j)
  let u := fundamentalGroupHom j y
  obtain ⟨_, hs, hk⟩ := arithmetic_exactSequence_of_isSepClosure k L T p y
  obtain ⟨g, rfl⟩ := hs σ
  have ha : u a ∈ α.toMonoidHom.ker := by
    change u a ∈ (arithmeticFundamentalGroupHom k L p (y ≫ j)).toMonoidHom.ker
    rw [hk]
    exact ⟨a, rfl⟩
  have h' : g * u a * g⁻¹ ∈ α.toMonoidHom.ker :=
    (inferInstance : α.toMonoidHom.ker.Normal).conj_mem _ ha g
  rw [hk] at h'
  obtain ⟨a', ha'⟩ := h'
  exact ⟨g, a', rfl, ha', geometricAbelianGaloisAction_mk_of_conjugate k L T p y g a a' ha'⟩

end AlgebraicGeometry.FiniteEtale
