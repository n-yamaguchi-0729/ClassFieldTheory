/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeDiscrete
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeMinimality
public import StacksFrontier.RingTheory.Henselian.Henselization.Defs
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import StacksFrontier.RingTheory.HenselizationUniverse.Basic

/-! # The henselization inside a complete discretely valued field

For a dense subfield of a complete discretely valued field, take its
relative separable closure in that field. The valuation ring of this
intermediate field is the henselization in the sense of Stacks, Tag 04GN.
The universal map from a henselization to these integers is injective
because its source is a DVR and it is injective on the original DVR.
Surjectivity follows from relative separable closedness over a dense
Henselian field. No excellence or perfectness assumption is needed. -/

@[expose] public section

namespace ValuationTheory.Henselian

open IsLocalRing

private theorem injective_dvr_algHom {A R S : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [Algebra A R] [IsLocalHom (algebraMap A R)] [Algebra A S]
    (hinj : Function.Injective (algebraMap A S)) (f : R →ₐ[A] S) :
    Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
  by_contra hne
  have hker := eq_maximalIdeal ((RingHom.ker_isPrime f.toRingHom).isMaximal hne)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_prime A
  have hmem : algebraMap A R π ∈ RingHom.ker f.toRingHom := by
    rw [hker]
    exact map_nonunit _ _ hπ.not_isUnit
  have he : f (algebraMap A R π) = 0 := RingHom.mem_ker.mp hmem
  rw [f.commutes] at he
  exact hπ.ne_zero (hinj (he.trans (map_zero _).symm))

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- The original valuation ring maps into the valuation ring on the
relative separable closure by restriction of the field inclusion. -/
noncomputable def separableIntegerMap (V : ValuationSubring L) :
    V.comap (algebraMap K L) →+* V.comap (algebraMap (separableClosure K L) L) :=
  (V.comap (algebraMap (separableClosure K L) L)).comapHom
    (algebraMap K (separableClosure K L))

private theorem exists_localHom_of_comap_eq {F M : Type*} [Field F] [Field M]
    (A : ValuationSubring F) (W : ValuationSubring M) (i : F →+* M) (h : W.comap i = A) :
    ∃ f : A →+* W, IsLocalHom f ∧ ∀ a, (f a : M) = i (a : F) := by
  subst A
  exact ⟨W.comapHom i, inferInstance, fun _ => rfl⟩

/-- If an extension of discrete valuation rings is a henselization,
its fraction field is initial among Henselian valued extensions.
The receiving valuation may have any rank. -/
theorem existsUnique_valuationEmbedding_of_isHenselization
    (A : ValuationSubring K) (B : ValuationSubring L)
    [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [IsHenselization A (ResidueField A) B]
    (hAB : ∀ a : A, (algebraMap A B a : L) = algebraMap K L (a : K))
    {M : Type*} [Field M] [Algebra K M] (W : ValuationSubring M) [HenselianLocalRing W]
    (hW : W.comap (algebraMap K M) = A) :
    ∃! φ : L →ₐ[K] M, W.comap φ.toRingHom = B := by
  obtain ⟨g, hg, hga⟩ := exists_localHom_of_comap_eq A W (algebraMap K M) hW
  let : Algebra A W := g.toAlgebra
  have : IsLocalHom (algebraMap A W) := hg
  have : IsLocalHom (algebraMap A B) := IsHenselization.isLocalHom (L := ResidueField A)
  have hind := StacksDraft.indEtale_of_isHenselization (R := ↥A) (ResidueField A) (Rh := ↥B)
  obtain ⟨f, hloc, huniq⟩ := StacksDraft.existsUnique_isLocalHom_of_indEtale (C := ↥W)
    hind (IsHenselization.residueField_map_bijective (R := ↥A) (Rh := ↥B)).2
  have hginj : Function.Injective g := fun a b h => Subtype.ext
    ((algebraMap K M).injective ((hga a).symm.trans
      ((congrArg (fun w : W => (w : M)) h).trans (hga b))))
  have hf := injective_dvr_algHom (show Function.Injective (algebraMap A W) from hginj) f
  have : IsLocalHom f.toRingHom := ⟨hloc.map_nonunit⟩
  obtain ⟨i, hi, e, he⟩ := exists_fractionRing_lift_comap_equiv L f.toRingHom hf
  have hcomp : i.comp (algebraMap K L) = algebraMap K M := by
    apply IsFractionRing.ringHom_ext (A := ↥A)
    intro a
    change i (algebraMap K L (a : K)) = algebraMap K M (a : K)
    rw [← hAB]
    refine (hi (algebraMap A B a)).trans ?_
    change (f (algebraMap A B a) : M) = _
    rw [f.commutes]
    exact hga a
  let φ : L →ₐ[K] M := { i with commutes' := RingHom.congr_fun hcomp }
  refine ⟨φ, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨r, hr⟩ := e.surjective ⟨x, hx⟩
      have hr' : (r : L) = x := (he r).symm.trans (congrArg Subtype.val hr)
      exact hr' ▸ r.property
    · intro x hx
      change i x ∈ W
      rw [show i x = (f ⟨x, hx⟩ : M) from hi ⟨x, hx⟩]
      exact (f ⟨x, hx⟩).property
  · intro ψ hψ
    obtain ⟨u, hu, hua⟩ := exists_localHom_of_comap_eq B W ψ.toRingHom hψ
    let u' : B →ₐ[A] W :=
      { u with
        commutes' := fun a => Subtype.ext (by
          change (u (algebraMap A B a) : M) = (g a : M)
          rw [hua, hga, hAB]
          exact ψ.commutes (a : K)) }
    have heq := huniq u' ⟨hu.map_nonunit⟩
    apply AlgHom.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := ↥B)
    intro b
    change ψ.toRingHom (b : L) = i (algebraMap B L b)
    rw [hi, ← hua]
    exact congrArg (fun w : W => (w : M)) (AlgHom.congr_fun heq b)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    (hd : DenseRange (algebraMap K L))

include hd

/-- Inside a Henselian valued extension of a dense discretely valued
subfield, the separable integers form the usual henselization. -/
theorem isHenselization_separableIntegerMap
    [HenselianRing (Valued.v : Valuation L Γ).valuationSubring
      (maximalIdeal (Valued.v : Valuation L Γ).valuationSubring)]
    [IsDiscreteValuationRing ↥((Valued.v : Valuation L Γ).valuationSubring.comap
      (algebraMap K L))] :
    let V := (Valued.v : Valuation L Γ).valuationSubring
    let A := V.comap (algebraMap K L)
    letI := (separableIntegerMap K V).toAlgebra
    IsHenselization A (ResidueField A) ↥(V.comap (algebraMap (separableClosure K L) L)) := by
  let V := (Valued.v : Valuation L Γ).valuationSubring
  let A := V.comap (algebraMap K L)
  let E := separableClosure K L
  let S := V.comap (algebraMap E L)
  let : Algebra A S := (separableIntegerMap K V).toAlgebra
  have : IsLocalHom (algebraMap A S) :=
    ValuationSubring.isLocalHom_comapHom S (algebraMap K E)
  have : HenselianLocalRing S := henselianLocalRing_separableClosure K V
  obtain ⟨R, _, _, _, _⟩ := exists_isHenselization_residueField A
  obtain ⟨T, _, _, _, _⟩ := exists_isHenselization_separableClosure A
  obtain ⟨_, _⟩ := (isDiscreteValuationRing_iff_henselizations A R T
    (SeparableClosure (ResidueField A))).1.mp ⟨inferInstance, inferInstance⟩
  have : IsLocalHom (algebraMap A R) := IsHenselization.isLocalHom (L := ResidueField A)
  have : HenselianLocalRing R := IsHenselization.henselian A (ResidueField A)
  have hind := StacksDraft.indEtale_of_isHenselization (R := ↥A) (ResidueField A) (Rh := R)
  obtain ⟨f, hloc, -⟩ := StacksDraft.existsUnique_isLocalHom_of_indEtale (C := ↥S)
    hind (IsHenselization.residueField_map_bijective (R := ↥A) (Rh := R)).2
  have hf : Function.Injective f := injective_dvr_algHom
    (fun _ _ h => Subtype.ext ((algebraMap K E).injective (congrArg Subtype.val h))) f
  let g := V.comapHom (algebraMap E L)
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext ((algebraMap E L).injective (congrArg (fun x : V => (x : L)) h))
  have : IsLocalHom f.toRingHom := ⟨hloc.map_nonunit⟩
  have : IsLocalHom (g.comp f.toRingHom) := RingHom.isLocalHom_comp _ _
  have hsur : Function.Surjective f := by
    intro x
    have hx : IsSeparable K (g x : L) := mem_separableClosure_iff.mp (x : E).property
    obtain ⟨r, hr⟩ := mem_range_of_isSeparable_of_denseRange hd (g.comp f.toRingHom)
      (hg.comp hf) (algebraMap A R) (fun a => by
        change (g (f (algebraMap A R a)) : L) = _
        rw [f.commutes]
        rfl) (g x) hx
    exact ⟨r, hg hr⟩
  let e := AlgEquiv.ofBijective f ⟨hf, hsur⟩
  exact StacksDraft.isHenselization_of_indEtale_of_surjective
    (StacksDraft.indEtale_of_equiv (RingEquiv.refl ↥A) e.toRingEquiv e.commutes hind)
    (bijective_residueFieldMap_intermediate_of_denseRange hd E).2

/-- The valuation ring on the relative separable closure in a complete
discretely valued field is the henselization of the original DVR. -/
theorem isHenselization_separableIntegerMap_of_complete
    [(Valued.v : Valuation L Γ).IsRankOneDiscrete] [CompleteSpace L] :
    let V := (Valued.v : Valuation L Γ).valuationSubring
    let A := V.comap (algebraMap K L)
    letI := (separableIntegerMap K V).toAlgebra
    IsHenselization A (ResidueField A) ↥(V.comap (algebraMap (separableClosure K L) L)) := by
  let := Valuations.rankOneDiscreteValuationSubring_isAdicComplete (K := L)
  have := isDiscreteValuationRing_comap_of_denseRange hd
  exact isHenselization_separableIntegerMap hd

/-- Every embedding of the ground field into a Henselian valued field
preserving the valuation ring extends uniquely to its relative separable
closure in a complete discretely valued field. -/
theorem existsUnique_valuationEmbedding_separableClosure
    [(Valued.v : Valuation L Γ).IsRankOneDiscrete] [CompleteSpace L]
    {M : Type*} [Field M] [Algebra K M] (W : ValuationSubring M) [HenselianLocalRing W]
    (hW : W.comap (algebraMap K M) =
      (Valued.v : Valuation L Γ).valuationSubring.comap (algebraMap K L)) :
    ∃! φ : separableClosure K L →ₐ[K] M, W.comap φ.toRingHom =
      (Valued.v : Valuation L Γ).valuationSubring.comap
        (algebraMap (separableClosure K L) L) := by
  let V := (Valued.v : Valuation L Γ).valuationSubring
  let A := V.comap (algebraMap K L)
  let E := separableClosure K L
  let B := V.comap (algebraMap E L)
  let : Algebra A B := (separableIntegerMap K V).toAlgebra
  have : IsHenselization A (ResidueField A) B :=
    isHenselization_separableIntegerMap_of_complete hd
  have : IsDiscreteValuationRing A := isDiscreteValuationRing_comap_of_denseRange hd
  have hd' : DenseRange (algebraMap E L) :=
    DenseRange.of_comp (g := algebraMap K E) hd
  have : IsDiscreteValuationRing B := isDiscreteValuationRing_comap_of_denseRange hd'
  exact existsUnique_valuationEmbedding_of_isHenselization A B (fun _ => rfl) W hW

end ValuationTheory.Henselian
