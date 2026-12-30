/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup

/-! # Lifting a field-valued point through a Galois component

The map to the fibre product is a monomorphism. This extra condition
specifies the residue field, which can change on passing to a dominating cover.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X T : Scheme.{u}} [ConnectedSpace X]

/-- Two lifts of the same geometric point differ by a deck transformation. -/
theorem exists_galois_deck_of_lifts (W : FiniteEtale X) [IsGalois W]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a b : Spec (.of Ω) ⟶ W.left)
    (h : a ≫ W.hom = b ≫ W.hom) :
    ∃ δ : Aut W, a ≫ δ.asIso.hom.left = b := by
  let z : Spec (.of Ω) ⟶ X := b ≫ W.hom
  let e := fiberObjEquivHom z W
  let x := e.symm (Over.homMk a h)
  let y := e.symm (Over.homMk b rfl)
  obtain ⟨δ, he⟩ := ((isGalois_iff_pretransitive (fiber z) W).mp
    (inferInstance : IsGalois W)).exists_smul_eq x y
  change (fiber z).map δ.asIso.hom x = y at he
  have ht := congrArg e he
  unfold e at ht
  rw [← fiberObjEquivHom_naturality] at ht
  have hx : fiberObjEquivHom z W x = Over.homMk a h := e.apply_symm_apply _
  have hy : fiberObjEquivHom z W y = Over.homMk b rfl := e.apply_symm_apply _
  rw [hx, hy] at ht
  exact ⟨δ, congrArg (fun m => m.left) ht⟩

/-- A connected Galois component of the pullback along a finite map. -/
theorem exists_mono_galois_lift [ConnectedSpace T] (i : T ⟶ X) [IsFinite i]
    (W : FiniteEtale X) [IsGalois W] :
    ∃ (V : FiniteEtale T) (_ : IsGalois V) (j : V.left ⟶ W.left) (_ : IsFinite j)
      (h : j ≫ W.hom = V.hom ≫ i), Mono (Limits.pullback.lift j V.hom h) := by
  let point := (T.algClosedPoint (Classical.arbitrary T)).hom
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber (point ≫ i)) W
  obtain ⟨V, f, _, _, hv, hf⟩ := exists_galoisComponent_pullback i point W inferInstance a
  let u : V.left ⟶ Limits.pullback W.hom i := f.left
  have : IsOpenImmersion u := ((FiniteEtale.mono_iff _ _ _ f).mp hf).1
  let j := u ≫ Limits.pullback.fst W.hom i
  have he : u ≫ Limits.pullback.snd W.hom i = V.hom := MorphismProperty.Over.w f
  have h : j ≫ W.hom = V.hom ≫ i := by
    unfold j
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, he]
  have : IsFinite (j ≫ W.hom) := by rw [h]; infer_instance
  refine ⟨V, hv, j, IsFinite.of_comp j W.hom, h, ?_⟩
  have hu : Limits.pullback.lift j V.hom h = u := by
    apply Limits.pullback.hom_ext
    · exact Limits.pullback.lift_fst _ _ _
    · exact (Limits.pullback.lift_snd _ _ _).trans he.symm
  rw [hu]
  infer_instance

end AlgebraicGeometry.FiniteEtale
