/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.FieldPoint
public import Nyll.SchemeTheory.Morphisms.FiniteFieldLift

/-! # Pushforward of cycles after extending a finite field -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {k : Type u} [Field k] [Finite k] (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "ι" F:max E:max => Spec.map (CommRingCat.ofHom (algebraMap F E))

/-- For two finite fields the residue degree is the dimension of the extension. -/
theorem residueDegree_specMap (s : Spec (.of K)) :
    (ι k K).residueDegree s = Module.finrank k K := by
  let e := (Scheme.Spec.residueFieldIsoOfField s).commRingCatIsoToRingEquiv
  have : Finite ((Spec (.of K)).residueField s) := Finite.of_equiv K e.symm.toEquiv
  have : Module.Finite k K := .of_finite
  have h := (ι k K).card_residueField_pow s
  rw [Nat.card_congr e.toEquiv, Nat.card_congr
    (Scheme.Spec.residueFieldIsoOfField ((ι k K) s)).commRingCatIsoToRingEquiv.toEquiv] at h
  exact Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card k)
    (h.symm.trans Module.natCard_eq_pow_finrank)

/-- The degree over a smaller field includes the degree of the extension. -/
theorem degree_comp_specMap {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) :
    degree (q ≫ ι k K) = Module.finrank k K • degree q := by
  apply hom_ext
  intro x
  rw [degree_point, residueDegree_comp, residueDegree_specMap, AddMonoidHom.smul_apply,
    degree_point, nsmul_eq_mul, Int.natCast_mul]

omit [Finite k] in
/-- A map between spectra induced by an extension of finite fields is finite. -/
theorem finite_specMap : IsFinite (ι k K) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr .of_finite)

/-- Pushforward of the unique point from a finite extension. -/
theorem push_spectrumPoint :
    let := finite_specMap (k := k) K
    push (ι k K) (spectrumPoint K) = Module.finrank k K • spectrumPoint k := by
  intro h
  rw [spectrumPoint, push_point, residueDegree_specMap]
  exact congrArg (fun x ↦ Module.finrank k K • point x) (Subsingleton.elim _ _)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- Every closed point lifts with total residual multiplicity equal to the
degree of the extension. -/
theorem exists_push_eq_finrank_smul_point (x : closedPoints X) :
    let := finite_specMap (k := k) K
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ a : ZeroCycle (Limits.pullback p (ι k K)),
      push (Limits.pullback.fst p (ι k K)) a = Module.finrank k K • point x := by
  intro hK hX
  let F := X.residueField x.val
  let t := X.fromSpecResidueField x.val
  have : IsClosedImmersion t := isClosed_singleton_iff_isClosedImmersion.mp x.property
  have : Finite F := p.finite_residueField_of_closed x
  let : Algebra k F := (Spec.preimage (t ≫ p)).hom.toAlgebra
  have ht : ι k F = t ≫ p := Spec.map_preimage _
  obtain ⟨E, _, _, _, v, he, hn⟩ := exists_liftSpec_finiteField (k := k) K F
  have := finite_specMap (k := F) E
  let f := Limits.pullback.fst p (ι k K)
  let y := Limits.pullback.lift ((ι F E) ≫ t) v (by rw [Category.assoc, ← ht, he])
  have hy : y ≫ f = (ι F E) ≫ t := Limits.pullback.lift_fst _ _ _
  have : IsProper (y ≫ f) := by rw [hy]; infer_instance
  have : IsProper y := IsProper.of_comp y f
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  refine ⟨fieldPoint (k := E) y, ?_⟩
  rw [← fieldPoint_comp]
  have hc : fieldPoint (y ≫ f) = fieldPoint ((ι F E) ≫ t) := by
    congr 1
  rw [hc, fieldPoint_comp, fieldPoint, push_spectrumPoint, hn, map_nsmul]
  exact congrArg (fun a ↦ Module.finrank k K • a) (fieldPoint_fromSpecResidueField x)

/-- After extension of constants, the cokernel of pushforward on cycles is
annihilated by the degree of the extension. -/
theorem exists_push_eq_finrank_smul (a : ZeroCycle X) :
    let := finite_specMap (k := k) K
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ b : ZeroCycle (Limits.pullback p (ι k K)),
      push (Limits.pullback.fst p (ι k K)) b = Module.finrank k K • a := by
  intro hK hX
  choose b hb using exists_push_eq_finrank_smul_point K p
  have he : (push (Limits.pullback.fst p (ι k K))).comp (lift b) =
      Module.finrank k K • AddMonoidHom.id (ZeroCycle X) := by
    apply hom_ext
    intro x
    rw [AddMonoidHom.comp_apply, lift_point, hb, AddMonoidHom.smul_apply]
    rfl
  exact ⟨lift b a, DFunLike.congr_fun he a⟩

end AlgebraicGeometry.ZeroCycle
