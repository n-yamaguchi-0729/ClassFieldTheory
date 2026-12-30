/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.IncidencePencil
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedSection
import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
import Nyll.SchemeTheory.Morphisms.ResidueFieldPoint
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Pointed fibrations on smooth projective surfaces over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace AlgebraicGeometry

private theorem smoothOfDimension {k : Type u} [Field k] {Z : Scheme.{u}}
    [IsIntegral Z] (f : Z ⟶ Spec (.of k)) [Smooth f] (n : ℕ)
    (h : topologicalKrullDim Z = (n : WithBot ℕ∞)) : SmoothOfRelativeDimension n f := by
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f n fun x ↦ ?_
  rw [topologicalKrullDimAt_fiber_eq,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Z f x, h]

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [Smooth p] [IsProper p] [GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

include hp hd

/-- The section of the pencil maps to the chosen rational point of the
original surface. For each prescribed curve every lift of its generic point
lies in the common open and remains there after any further shrinking
of the base to a nonempty open. -/
theorem exists_horizontalPencil_coprime_of_rationalPoint (a : Spec (.of k) ⟶ X)
    (ha : a ≫ p = 𝟙 _) {A : Set X} (hA : A.Finite)
    (hη : ∀ η ∈ A, ¬ IsClosed ({η} : Set X) ∧ ¬ IsGenericPoint η Set.univ)
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
      ∃ F : PointedCurveFibration (pullback.snd p t),
        F.σ ≫ F.i ≫ pullback.fst p t = F.toBase ≫ t ≫ a ∧
        ∀ η : ↥(pullback p t), pullback.fst p t η ∈ A →
          ∃ z : F.U, F.i (F.e z) = η ∧
            ∀ O : F.W.Opens, O.carrier.Nonempty → F.π (F.e z) ∈ O := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id p a ha
  have hS : (Set.range a.base).Finite := Set.finite_range _
  have hc : ∀ x ∈ Set.range a.base, IsClosed ({x} : Set X) := by
    rintro _ ⟨z, rfl⟩
    rw [← Set.image_singleton]
    exact a.isClosedMap _ isClosed_singleton
  have h2 : topologicalKrullDim X = ((0 + 2 : ℕ) : WithBot ℕ∞) := hd
  have hd0 : ¬ topologicalKrullDim X ≤ 0 := by
    rw [hd]
    exact not_le_of_gt (by exact_mod_cast Nat.zero_lt_two)
  obtain ⟨T, hT, hcT, hST, ⟨y, hy⟩, marks⟩ := exists_finite_specialization_marks hd0 hA
    (fun η h ↦ ⟨(hη η h).1, fun e ↦ (hη η h).2 (e.symm ▸ genericPoint_spec X)⟩) hS hc
  obtain ⟨K, fld, fin, alg, cop, M, inv, s, _, _, hs, hg, _, he, hr, _, w, hw, hwT⟩ :=
    exists_smooth_ample_pencil_coprime_through p hp h2 hS hc hT hcT hST m hm
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let r := pullback.fst p t
  let q := pullback.snd p t
  let j := (zeroScheme (pullback p t) M s).subschemeι
  have : IsIntegral (pullback p t) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsIntegral (zeroScheme (pullback p t) M s).subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ q)
  have : SmoothOfRelativeDimension 2 q := smoothOfDimension q 2
    ((topologicalKrullDim_baseChange k K r q p (IsPullback.of_hasPullback _ _)).trans h2)
  have hs' : SmoothOfRelativeDimension 1 (j ≫ q) := smoothOfDimension _ 1 he
  let b := pullback.lift (t ≫ a) (𝟙 _) (f := p) (g := t)
    (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  have hb : b ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hbr : b ≫ r = t ≫ a := pullback.lift_fst _ _ _
  have hba (z : Spec (.of K)) : r (b z) ∈ Set.range a.base :=
    ⟨t z, congrArg (fun f : Spec (.of K) ⟶ X ↦ f z) hbr.symm⟩
  have : Surjective t := ⟨Function.surjective_to_subsingleton _⟩
  have : IsFinite t :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr Module.Finite.of_finite)
  obtain ⟨y', hy'⟩ := r.surjective y
  have hty : r y' ∈ T := hy'.symm ▸ hy
  have hTj : ∀ x, r x ∈ T → x ∈ Set.range j := fun x hx ↦ hr x (Or.inr hx)
  obtain ⟨F, hF, hhor⟩ := PointedCurveFibration.of_sections q M (hp.baseChange t) s w hs'
    inferInstance b hb (by
      rintro _ ⟨z, rfl⟩
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact hr _ (Or.inl (hba z)))
    (by rintro _ ⟨z, rfl⟩; exact hw _ (hba z))
    ⟨y', by
      rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
      exact hTj _ hty, hwT _ hty⟩
  refine ⟨K, fld, fin, alg, cop, F, ?_, ?_⟩
  · change F.σ ≫ F.i ≫ r = F.toBase ≫ t ≫ a
    rw [← Category.assoc, hF, Category.assoc, hbr]
  · intro η hηA
    obtain ⟨h₁, h₂⟩ := marks _ hηA
    obtain ⟨hηD, x, hx, hxT⟩ := pencil_marks_lift r r.isClosedMap
      (zeroScheme _ M s) (by simpa only [zero_add, Nat.cast_one] using he)
      hTj h₁ h₂ (hη _ hηA).1
    refine hhor η hηD ⟨x, hx, ?_, hwT x hxT⟩
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
    exact hTj x hxT

/-- The section of the pencil maps to the chosen rational point of the
original surface. The field extension degree can avoid any prescribed primes. -/
theorem exists_pointedCurveFibration_coprime_of_rationalPoint (a : Spec (.of k) ⟶ X)
    (ha : a ≫ p = 𝟙 _) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
      ∃ F : PointedCurveFibration (pullback.snd p t),
        F.σ ≫ F.i ≫ pullback.fst p t = F.toBase ≫ t ≫ a := by
  obtain ⟨K, fld, fin, alg, cop, F, hF, -⟩ :=
    exists_horizontalPencil_coprime_of_rationalPoint p hp hd a ha Set.finite_empty
      (fun _ h ↦ h.elim) m hm
  exact ⟨K, fld, fin, alg, cop, F, hF⟩

/-- A prescribed closed base point becomes a rational base point after
first extending to its residue field. Both steps preserve the coprimality
requirement. We retain this point for a second choice of pencil. -/
theorem exists_horizontalPencil_coprime_with_basePoint (x : closedPoints X)
    {A : Set X} (hA : A.Finite)
    (hη : ∀ η ∈ A, ¬ IsClosed ({η} : Set X) ∧ ¬ IsGenericPoint η Set.univ)
    (m : ℕ) (hm : 0 < m) (hx : Nat.Coprime (p.residueDegree x.val) m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (X' : Scheme.{u}) (r : X' ⟶ X) (q : X' ⟶ Spec (.of K)),
        IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        IsProjectiveMorphism q ∧
        ∃ (c : Spec (.of K) ⟶ X') (F : PointedCurveFibration q),
          c ≫ q = 𝟙 _ ∧ (∀ z, r (c z) = x.val) ∧ F.σ ≫ F.i = F.toBase ≫ c ∧
          ∀ η : X', r η ∈ A → ∃ z : F.U, F.i (F.e z) = η ∧
            ∀ O : F.W.Opens, O.carrier.Nonempty → F.π (F.e z) ∈ O := by
  let E := (X.residueField x.val : Type u)
  have : Finite E := p.finite_residueField_of_closed x
  let a := X.fromSpecResidueField x.val
  let : Algebra k E := Scheme.pointResidueAlgebra p x.val
  have : Module.Finite k E := .of_finite
  have hdE : p.residueDegree x.val = Module.finrank k E := by
    have h := p.card_residueField_pow x.val
    rw [Nat.card_congr
      (Scheme.Spec.residueFieldIsoOfField (p x.val)).commRingCatIsoToRingEquiv.toEquiv] at h
    exact Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card k)
      (h.symm.trans Module.natCard_eq_pow_finrank)
  rw [hdE] at hx
  let t := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let r := pullback.fst p t
  let q := pullback.snd p t
  let b : Spec (.of E) ⟶ pullback p t := (Scheme.pointResidueSection p x.val).val
  have hb : b ≫ q = 𝟙 _ := (Scheme.pointResidueSection p x.val).property
  have hbr : b ≫ r = a := pullback.lift_fst _ _ _
  have he := (topologicalKrullDim_baseChange k E r q p
    (IsPullback.of_hasPullback _ _)).trans hd
  have : Surjective t := ⟨Function.surjective_to_subsingleton _⟩
  have : IsFinite t :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hA' : (r.base ⁻¹' A).Finite := r.finite_preimage hA
  have hη' : ∀ η ∈ r.base ⁻¹' A, ¬ IsClosed ({η} : Set _) ∧ ¬ IsGenericPoint η Set.univ := by
    intro η h
    constructor
    · intro hcl
      apply (hη _ h).1
      rw [← Set.image_singleton]
      exact r.isClosedMap _ hcl
    · intro hgen
      apply (hη _ h).2
      have h' := hgen.image (f := r.base) r.continuous
      rwa [Set.image_univ, r.surjective.denseRange.closure_range] at h'
  obtain ⟨K, fld, fin, alg, cop, F, hF, hhor⟩ :=
    exists_horizontalPencil_coprime_of_rationalPoint q (hp.baseChange t) he b hb hA' hη' m hm
  let : Algebra k K := Algebra.compHom K (algebraMap k E)
  have : IsScalarTower k E K := .of_algebraMap_eq fun _ ↦ rfl
  let t' := Spec.map (CommRingCat.ofHom (algebraMap E K))
  have htt : t' ≫ t = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Spec.map_comp]
    rfl
  let c : Spec (.of K) ⟶ pullback q t' :=
    pullback.lift (t' ≫ b) (𝟙 _)
      (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp])
  have hc : c ≫ pullback.snd q t' = 𝟙 _ := pullback.lift_snd _ _ _
  have hcr : c ≫ pullback.fst q t' = t' ≫ b := pullback.lift_fst _ _ _
  refine ⟨K, fld, fin, inferInstance, ?_, pullback q t', pullback.fst q t' ≫ r,
    pullback.snd q t', ?_, (hp.baseChange t).baseChange t', c, F, hc, ?_, ?_, hhor⟩
  · rw [← Module.finrank_mul_finrank k E K]
    exact Nat.Coprime.mul_left hx cop
  · rw [← htt]
    exact (IsPullback.of_hasPullback q t').paste_horiz (IsPullback.of_hasPullback p t)
  · intro z
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, hcr, Category.assoc, hbr]
    exact Scheme.fromSpecResidueField_apply x.val (t' z)
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hcr]
      exact hF
    · rw [Category.assoc, F.comm, ← Category.assoc, F.section_comp,
        Category.id_comp, Category.assoc, hc, Category.comp_id]

/-- A pencil horizontal along finitely many curves and based at a
prescribed closed point after an extension of coprime degree. -/
theorem exists_horizontalPencil_coprime_of_closedPoint (x : closedPoints X)
    {A : Set X} (hA : A.Finite)
    (hη : ∀ η ∈ A, ¬ IsClosed ({η} : Set X) ∧ ¬ IsGenericPoint η Set.univ)
    (m : ℕ) (hm : 0 < m) (hx : Nat.Coprime (p.residueDegree x.val) m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (X' : Scheme.{u}) (r : X' ⟶ X) (q : X' ⟶ Spec (.of K)),
        IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ F : PointedCurveFibration q, (∀ z : F.W, r (F.i (F.σ z)) = x.val) ∧
          ∀ η : X', r η ∈ A → ∃ z : F.U, F.i (F.e z) = η ∧
            ∀ O : F.W.Opens, O.carrier.Nonempty → F.π (F.e z) ∈ O := by
  obtain ⟨K, fld, fin, alg, cop, P, r, q, h, _, c, F, _, hc, hF, hhor⟩ :=
    exists_horizontalPencil_coprime_with_basePoint p hp hd x hA hη m hm hx
  refine ⟨K, fld, fin, alg, cop, P, r, q, h, F, ?_, hhor⟩
  intro z
  change r ((F.σ ≫ F.i) z) = x.val
  rw [hF, Scheme.Hom.comp_apply]
  exact hc _

/-- A point of degree prime to `m` yields a fibration after a finite
extension whose degree is still prime to `m`. -/
theorem exists_pointedCurveFibration_coprime_of_closedPoint (x : closedPoints X)
    (m : ℕ) (hm : 0 < m) (hx : Nat.Coprime (p.residueDegree x.val) m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (X' : Scheme.{u}) (r : X' ⟶ X) (q : X' ⟶ Spec (.of K)),
        IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ F : PointedCurveFibration q, ∀ z : F.W, r (F.i (F.σ z)) = x.val := by
  obtain ⟨K, fld, fin, alg, cop, P, r, q, h, F, hF, -⟩ :=
    exists_horizontalPencil_coprime_of_closedPoint p hp hd x Set.finite_empty
      (fun _ h ↦ h.elim) m hm hx
  exact ⟨K, fld, fin, alg, cop, P, r, q, h, F, hF⟩

/-- Every smooth geometrically integral projective surface over a finite
field becomes birational to a pointed curve fibration after a finite
extension of the ground field. -/
theorem exists_pointedCurveFibration :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
      (X' : Scheme.{u}) (r : X' ⟶ X) (q : X' ⟶ Spec (.of K)),
      IsPullback r q p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      Nonempty (PointedCurveFibration q) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set X).Nonempty) isClosed_univ.isLocallyClosed
  obtain ⟨K, fld, fin, alg, _, P, r, q, h, F, _⟩ :=
    exists_pointedCurveFibration_coprime_of_closedPoint p hp hd ⟨x, hx⟩ 1
      Nat.one_pos (Nat.coprime_one_right _)
  exact ⟨K, fld, fin, alg, P, r, q, h, ⟨F⟩⟩

end AlgebraicGeometry
