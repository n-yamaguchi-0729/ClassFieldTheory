/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverIntegers
public import Mathlib.RingTheory.Finiteness.Finsupp
import Nyll.SchemeTheory.Cycles.Zero.Support
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.LocalizationSequence
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-! # Finite generation by localization and integral components -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.IntegerChowZero

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p]

/-- It suffices to hit the class of each closed point. -/
theorem surjective_of_points {A : Type*} [AddCommGroup A] (f : A →+ IntegerChowZero p)
    (h : ∀ x, classOf p (ZeroCycle.point x) ∈ f.range) : Function.Surjective f := by
  have he : QuotientAddGroup.mk' f.range = 0 := by
    apply hom_ext p (A := IntegerChowZero p ⧸ f.range)
    intro x
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h x)
  intro a
  change a ∈ f.range
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he a)

/-- A closed cover by finitely many subschemes gives a surjective sum
of proper pushforwards, with no degree factors to invert. -/
theorem fg_of_closed_cover {ι : Type*} [Finite ι] (Y : ι → Scheme.{u})
    (i : ∀ t, Y t ⟶ X) [∀ t, IsClosedImmersion (i t)]
    (h : ∀ x : closedPoints X, ∃ t, x.val ∈ Set.range (i t))
    (hf : ∀ t, Module.Finite ℤ (IntegerChowZero (i t ≫ p))) :
    Module.Finite ℤ (IntegerChowZero p) := by
  classical
  have := p.arithmetic_jacobson
  let := Fintype.ofFinite ι
  let M := fun t => IntegerChowZero (i t ≫ p)
  let g := fun t => push (i t ≫ p) p (i t) rfl
  let f : (∀ t, M t) →+ IntegerChowZero p :=
    ∑ t, (g t).comp (Pi.evalAddMonoidHom M t)
  apply Module.Finite.of_surjective f.toIntLinearMap
  apply surjective_of_points p f
  intro x
  obtain ⟨t, ht⟩ := h x
  obtain ⟨y, hy⟩ := ZeroCycle.exists_push_point_of_mem_range (i t) x ht
  let b : M t := classOf (i t ≫ p) (ZeroCycle.point y)
  refine ⟨Pi.single t b, ?_⟩
  rw [show f (Pi.single t b) = ∑ u, g u (Pi.single t b u) by
    simp only [f, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]; rfl,
    Fintype.sum_eq_single t, Pi.single_eq_same]
  · exact (push_classOf (i t ≫ p) p (i t) rfl _).trans (congrArg _ hy)
  · intro u hu
    rw [Pi.single_eq_of_ne hu, map_zero]

/-- Only the reduced irreducible components need to be considered. -/
theorem fg_of_integral_subschemes
    (h : ∀ {T : Scheme.{u}} [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i],
      Module.Finite ℤ (IntegerChowZero (i ≫ p))) : Module.Finite ℤ (IntegerChowZero p) := by
  have := p.arithmetic_noetherian
  let I := irreducibleComponents X
  have : Finite I := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let V (t : I) := Scheme.IdealSheafData.vanishingIdeal
    (⟨t.val, isClosed_of_mem_irreducibleComponents t.val t.property⟩ : Closeds X)
  have (t : I) : IsIntegral (V t).subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨Subtype.irreducibleSpace t.property.1,
        Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _⟩
  refine fg_of_closed_cover p (fun t => (V t).subscheme) (fun t => (V t).subschemeι)
    (fun x => ?_) (fun t => h (V t).subschemeι)
  let t : I := ⟨irreducibleComponent x.val, irreducibleComponent_mem_irreducibleComponents _⟩
  exact ⟨t, ⟨⟨x.val, mem_irreducibleComponent⟩, rfl⟩⟩

omit [QuasiCompact p] in
/-- Exactness for the complementary open suffices. No splitting of
the restriction map or injectivity on the closed part is needed. -/
theorem fg_of_localization {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (V : X.Opens) (he : Set.range i = (Set.range V.ι)ᶜ)
    (hY : Module.Finite ℤ (IntegerChowZero (i ≫ p)))
    (hV : Module.Finite ℤ (IntegerChowZero (V.ι ≫ p))) : Module.Finite ℤ (IntegerChowZero p) := by
  let f := chowPushforwardOfIsClosedImmersion integerChowSituation (i ≫ p) p i rfl 0
  let g := chowGroupOpensRestrictOfIsOpenImmersion integerChowSituation p V 0
  exact Module.Finite.of_exact (f := f.toIntLinearMap) (g := g.toIntLinearMap)
    (exact_chowPushforward_chowGroupOpensRestrict integerChowSituation p (i ≫ p) i rfl V he 0)
    (surjective_chowGroupOpensRestrictOfIsOpenImmersion integerChowSituation p V 0)

omit [QuasiCompact p] in
theorem fg_of_eq {q : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType q]
    (h : Module.Finite ℤ (IntegerChowZero q)) : Module.Finite ℤ (IntegerChowZero p) := by
  have := specULiftZIsTerminal.hom_ext p q
  subst q
  exact h

/-- Noetherian induction reduces finite generation on arbitrary arithmetic
schemes to a single nonempty open on each integral closed subscheme. -/
theorem fg_of_dense_opens
    (h : ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i],
      ∃ V : Y.Opens, Nonempty V.toScheme ∧ Module.Finite ℤ (IntegerChowZero (V.ι ≫ i ≫ p))) :
    Module.Finite ℤ (IntegerChowZero p) := by
  have := p.arithmetic_noetherian
  let P (Z : Closeds X) : Prop :=
    ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i],
      Set.range i = Z → Module.Finite ℤ (IntegerChowZero (i ≫ p))
  have hall (Z : Closeds X) : P Z := by
    have hwf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
    induction Z using hwf.induction with
    | h Z ih =>
      intro Y hY i hi he
      obtain ⟨V, hv, hf⟩ := h i
      let J := Scheme.IdealSheafData.vanishingIdeal V.compl
      have hc : Set.range J.subschemeι = (Set.range V.ι)ᶜ := by
        rw [J.range_subschemeι, Scheme.Opens.range_ι]
        rfl
      apply fg_of_localization (i ≫ p) J.subschemeι V hc _ hf
      apply fg_of_integral_subschemes
      intro T hT j hj
      let k := j ≫ J.subschemeι ≫ i
      let W : Closeds X := ⟨Set.range k, k.isClosedMap.isClosed_range⟩
      have hw : W < Z := by
        refine lt_of_le_not_ge ?_ ?_
        · change Set.range k ⊆ (Z : Set X)
          rw [← he]
          rintro _ ⟨t, rfl⟩
          exact ⟨J.subschemeι (j t), rfl⟩
        · intro e
          obtain ⟨v⟩ := hv
          have hz : i (V.ι v) ∈ (Z : Set X) := he ▸ Set.mem_range_self _
          obtain ⟨t, ht⟩ := e hz
          have he' : J.subschemeι (j t) = V.ι v := i.isClosedEmbedding.injective ht
          have hm : V.ι v ∈ Set.range J.subschemeι := ⟨j t, he'⟩
          rw [hc] at hm
          exact hm (Set.mem_range_self _)
      have ht : Module.Finite ℤ (IntegerChowZero ((j ≫ J.subschemeι ≫ i) ≫ p)) :=
        ih W hw k rfl
      exact fg_of_eq _ ht
  apply fg_of_integral_subschemes
  intro Y hY i hi
  exact hall ⟨Set.range i, i.isClosedMap.isClosed_range⟩ i rfl

end AlgebraicGeometry.IntegerChowZero
