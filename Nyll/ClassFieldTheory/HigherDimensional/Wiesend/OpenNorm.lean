/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CoverSequences

/-! # Openness of norms before separation

A connected Galois refinement of the pullback to a normalized curve
suffices, even if the pullback itself is disconnected. Its norm subgroup
is open by the unrestricted one-dimensional theorem.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.FiniteEtale

/-- A connected cover over a connected test scheme mapping into a given
cover of the base. No normality assumption on the base is used. -/
theorem exists_galois_lift_of_finite {X C : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace C]
    (i : C ⟶ X) [IsFinite i] (W : FiniteEtale X) [ConnectedSpace W.left] :
    ∃ (V : FiniteEtale C) (_ : IsGalois V) (j : V.left ⟶ W.left), IsFinite j ∧
      j ≫ W.hom = V.hom ≫ i := by
  have : IsConnected W := isConnected_of_connectedSpace_left W
  let w := (C.algClosedPoint (Classical.arbitrary C)).hom
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber (w ≫ i)) W
  let b := (pullbackFiberIso i w).inv.app W a
  obtain ⟨V, f, hV⟩ := exists_hom_from_galois_of_fiber_nonempty
    (fiber w) ((pullback i).obj W) ⟨b⟩
  let u : V.left ⟶ Limits.pullback W.hom i := f.left
  let j : V.left ⟶ W.left := u ≫ Limits.pullback.fst W.hom i
  have he : j ≫ W.hom = V.hom ≫ i := by
    have hf : u ≫ Limits.pullback.snd W.hom i = V.hom := MorphismProperty.Over.w f
    unfold j
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hf]
  have : IsFinite (j ≫ W.hom) := by rw [he]; infer_instance
  exact ⟨V, hV, j, IsFinite.of_comp j W.hom, he⟩

end AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

theorem push_normalization (C : ClosedCurve p) (a : CurveClasses C.base) :
    push C.base p C.inclusion C.inclusion_base ((curveEquiv C.base).symm a) =
      fromCurve p C a := by
  have h : (𝟙 C.normalized ≫ C.inclusion) ≫ p = C.base := by
    rw [Category.id_comp, C.inclusion_base]
  rw [curveEquiv_symm, push_fromTest _ _ _ _ _ _ _ h, ← fromTest_inclusion]
  simp only [Category.id_comp]

private theorem push_eq_of_eq {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    {i j : Y ⟶ X} [IsFinite i] [IsFinite j] (hi : i ≫ p = q) (hj : j ≫ p = q)
    (he : i = j) : push q p i hi = push q p j hj := by
  subst j
  rfl

theorem push_square {Y Z T : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (r : Z ⟶ Spec (.of k)) [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]
    (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ X) [IsFinite f] (i : Z ⟶ X) [IsFinite i]
    (j : T ⟶ Y) [IsFinite j] (g : T ⟶ Z) [IsFinite g]
    (hf : f ≫ p = q) (hi : i ≫ p = r) (hj : j ≫ q = s) (hg : g ≫ r = s)
    (he : j ≫ f = g ≫ i) (b : Classes s) :
    push q p f hf (push s q j hj b) = push r p i hi (push s r g hg b) := by
  have h₁ : (j ≫ f) ≫ p = s := by rw [Category.assoc, hf, hj]
  have h₂ : (g ≫ i) ≫ p = s := by rw [Category.assoc, hi, hg]
  exact DFunLike.congr_fun (((push_comp s q j hj p f hf h₁).symm.trans
    (push_eq_of_eq p s h₁ h₂ he)).trans (push_comp s r g hg p i hi h₂)) b

/-- Compatibility with a finite square over a normalized curve. -/
theorem norm_le_comap (W : FiniteEtale X) (C : ClosedCurve p) (V : FiniteEtale C.normalized)
    (j : V.left ⟶ W.left) [IsFinite j] (hj : j ≫ W.hom = V.hom ≫ C.inclusion) :
    normSubgroup C.base V ≤ (normSubgroup p W).comap
      (push C.base p C.inclusion C.inclusion_base) := by
  rintro _ ⟨b, rfl⟩
  have hw : j ≫ W.hom ≫ p = V.hom ≫ C.base := by
    rw [← Category.assoc, hj, Category.assoc, C.inclusion_base]
  refine ⟨push (V.hom ≫ C.base) (W.hom ≫ p) j hw b, ?_⟩
  exact push_square p (W.hom ≫ p) C.base (V.hom ≫ C.base) W.hom C.inclusion j V.hom
    rfl C.inclusion_base hw rfl hj b

variable [ConnectedSpace X] (W : FiniteEtale X) [ConnectedSpace W.left]

/-- Unconditional openness of the full norm subgroup of a connected
finite étale cover, also for singular bases and wild ramification. -/
theorem isOpen_normSubgroup : IsOpen (normSubgroup p W : Set (Classes p)) := by
  apply (isOpen_subgroup_iff p _).mpr
  intro C
  obtain ⟨V, _, j, _, hj⟩ := exists_galois_lift_of_finite C.inclusion W
  have := connectedSpace_left_of_isConnected V
  have hopen := (CoverSequences.norm_open_finite (curve_coverSequences C.base) V).1
  let e := (curveEquiv C.base).symm
  let H := (normSubgroup C.base V).comap e.toAddEquiv.toAddMonoidHom
  have hH : IsOpen (H : Set (CurveClasses C.base)) := hopen.preimage e.continuous
  apply AddSubgroup.isOpen_mono (H₁ := H)
    (H₂ := (normSubgroup p W).comap (fromCurve p C)) _ hH
  intro a ha
  change fromCurve p C a ∈ normSubgroup p W
  rw [← push_normalization]
  exact norm_le_comap p W C V j hj ha

end HigherDimensionalClassFieldTheory.Wiesend
