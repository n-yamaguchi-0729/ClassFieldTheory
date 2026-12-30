/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilImage
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.SurfacePencil
public import Nyll.SchemeTheory.Topology.SurfaceBoundary
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! # Two pencils covering a surface outside finitely many closed points -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Given a nonempty open `V` of a surface, one can choose a pencil which,
after *any* shrinking of its base, covers the complement of the inverse
image of `V` up to a finite closed set. In particular `V` can be the open
already treated using a first pencil. -/
theorem exists_complementaryPencil_coprime_of_closedPoint [Finite k]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (x : closedPoints X) (m : ℕ) (hm : 0 < m) (hx : Nat.Coprime (p.residueDegree x.val) m)
    (V : X.Opens) (hV : V.carrier.Nonempty) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (X' : Scheme.{u}) (r : X' ⟶ X) (q : X' ⟶ Spec (.of K)),
        IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ F : PointedCurveFibration q, (∀ z : F.W, r (F.i (F.σ z)) = x.val) ∧
          ∀ O : F.W.Opens, O.carrier.Nonempty →
            ((r.base ⁻¹' (V : Set X) ∪ (F.openImage O : Set X'))ᶜ).Finite := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian p
  let A := {η ∈ (V : Set X)ᶜ | ¬ IsClosed ({η} : Set X)}
  have hV' : (V : Set X)ᶜ ≠ Set.univ := by
    obtain ⟨z, hz⟩ := hV
    intro he
    have h : z ∈ (V : Set X)ᶜ := by rw [he]; trivial
    exact h hz
  have hA : A.Finite :=
    finite_nonclosedPoints_of_isClosed_of_ne_univ hd.le V.isOpen.isClosed_compl hV'
  have hη : ∀ η ∈ A, ¬ IsClosed ({η} : Set X) ∧ ¬ IsGenericPoint η Set.univ := by
    intro η h
    refine ⟨h.2, fun hg ↦ h.1 ?_⟩
    obtain ⟨z, hz⟩ := hV
    exact (hg.specializes (Set.mem_univ z)).mem_open V.isOpen hz
  obtain ⟨K, fld, fin, alg, cop, P, r, q, h, F, hF, hhor⟩ :=
    exists_horizontalPencil_coprime_of_closedPoint p hp hd x hA hη m hm hx
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr Module.Finite.of_finite)
  have : IsFinite r := MorphismProperty.of_isPullback (P := @IsFinite) h.flip inferInstance
  refine ⟨K, fld, fin, alg, cop, P, r, q, h, F, hF, ?_⟩
  intro O hO
  let C := (r.base ⁻¹' (V : Set X) ∪ (F.openImage O : Set P))ᶜ
  have hc : IsClosed C :=
    ((V.isOpen.preimage r.continuous).union (F.openImage O).isOpen).isClosed_compl
  have hcl : r.base '' C ⊆ closedPoints X := by
    rintro _ ⟨η, hηC, rfl⟩
    change IsClosed ({r η} : Set X)
    by_contra hn
    have hηA : r η ∈ A := ⟨fun he ↦ hηC (Or.inl he), hn⟩
    obtain ⟨z, hz, hzO⟩ := hhor η hηA
    exact hηC (Or.inr ((F.mem_openImage_iff O _).2 ⟨z, hzO O hO, hz⟩))
  have hfin := finite_of_isClosed_of_subset_closedPoints (r.isClosedMap _ hc) hcl
  exact (r.finite_preimage hfin).subset (Set.subset_preimage_image r.base C)

/-- The second pencil can be chosen after shrinking the base of the
first. The two sections map to the same rational point on the first
extended surface, above the prescribed centre on the original surface.
The degrees of the two extensions are each coprime to `m`. -/
theorem exists_twoPencils_coprime_of_closedPoint [Finite k]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (x : closedPoints X) (m : ℕ) (hm : 0 < m) (hx : Nat.Coprime (p.residueDegree x.val) m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (P : Scheme.{u}) (r : P ⟶ X) (q : P ⟶ Spec (.of K)),
        IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ (x' : closedPoints P) (F : PointedCurveFibration q),
          r x'.val = x.val ∧ q.residueDegree x'.val = 1 ∧ (∀ z : F.W, F.i (F.σ z) = x'.val) ∧
          ∀ O : F.W.Opens, O.carrier.Nonempty →
            ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : Algebra K L),
              Nat.Coprime (Module.finrank K L) m ∧
              ∃ (Q : Scheme.{u}) (s : Q ⟶ P) (t : Q ⟶ Spec (.of L)),
                IsPullback s t q (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧
                ∃ G : PointedCurveFibration t, (∀ z : G.W, s (G.i (G.σ z)) = x'.val) ∧
                  ∀ U : G.W.Opens, U.carrier.Nonempty →
                    ((s.base ⁻¹' (F.openImage O : Set P) ∪ (G.openImage U : Set Q))ᶜ).Finite := by
  obtain ⟨K, fld, fin, alg, cop, P, r, q, h, hq, c, F, hs, hc, hF, -⟩ :=
    exists_horizontalPencil_coprime_with_basePoint p hp hd x Set.finite_empty
      (fun _ h ↦ h.elim) m hm hx
  have : IsProper q := isProper_of_isProjectiveMorphism q hq
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) h inferInstance
  have hd' := (topologicalKrullDim_baseChange k K r q p h).trans hd
  have : IsClosedImmersion c := isClosedImmersion_of_comp_eq_id q c hs
  let y : Spec (.of K) := IsLocalRing.closedPoint K
  have hy : IsClosed ({c y} : Set P) := by
    rw [← Set.image_singleton]
    exact c.isClosedMap _ isClosed_singleton
  let x' : closedPoints P := ⟨c y, hy⟩
  have he : q.residueDegree x'.val = 1 := by
    have hmul := residueDegree_comp c q y
    rw [hs, Scheme.Hom.residueDegree_id] at hmul
    exact Nat.eq_one_of_mul_eq_one_right hmul.symm
  refine ⟨K, fld, fin, alg, cop, P, r, q, h, x', F, hc y, he, ?_, ?_⟩
  · intro z
    change (F.σ ≫ F.i) z = c y
    rw [hF, Scheme.Hom.comp_apply]
    exact congrArg (fun t ↦ c t) (Subsingleton.elim _ _)
  · intro O hO
    exact exists_complementaryPencil_coprime_of_closedPoint q hq hd' x' m hm
      (by rw [he]; exact Nat.coprime_one_left _) (F.openImage O) (F.openImage_nonempty O hO)

end AlgebraicGeometry
