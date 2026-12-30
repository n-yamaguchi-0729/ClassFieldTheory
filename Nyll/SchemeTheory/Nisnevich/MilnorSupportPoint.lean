/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportExcision
public import Nyll.SchemeTheory.Nisnevich.HenselianPoint
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary

/-! # The open and local cohomology descriptions at the closed point of a DVR -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

local notation "D" => Spec (CommRingCat.of R)

local notation "P" => punctured {closedPointOfLocal R}

theorem range_puncture :
    Set.range (puncture (𝟙 (D)) F).left = ((P) : Set (D)) := by
  change Set.range (Spec.map (CommRingCat.ofHom (algebraMap R F))) = _
  rw [range_SpecMap_fractionField_of_dvr]
  ext z
  change z ≠ closedPoint R ↔ z ∈ (P)
  rw [mem_punctured]
  simp only [Finset.mem_singleton, forall_eq]
  exact ne_comm

/-- The canonical comparison of the top open to the identity test object. -/
def topComparison : testObj (⊤ : (D).Opens) ⟶ Etale.mk (𝟙 (D)) :=
  MorphismProperty.Over.homMk (⊤ : (D).Opens).ι (Category.comp_id _)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem range_topComparison : Set.range (topComparison R).left = Set.univ :=
  Opens.range_ι (⊤ : (D).Opens)

theorem range_punctured_test :
    Set.range (testMap (le_top : (P) ≤ ⊤) ≫ topComparison R).left ⊆
      Set.range (puncture (𝟙 (D)) F).left := by
  rw [range_puncture]
  rintro _ ⟨z, rfl⟩
  change (⊤ : (D).Opens).ι ((testMap (le_top : (P) ≤ ⊤)).left z) ∈ (P)
  rw [testMap_ι_apply]
  exact z.property

/-- The canonical comparison of the punctured open to the field test object. -/
def punctureComparison : testObj (P) ⟶ Etale.mk (atFraction (𝟙 (D)) F) :=
  openFactor (puncture (𝟙 (D)) F) (testMap le_top ≫ topComparison R)
    (range_punctured_test R F)

theorem punctureComparison_comp :
    punctureComparison R F ≫ puncture (𝟙 (D)) F =
      testMap (le_top : (P) ≤ ⊤) ≫ topComparison R :=
  openFactor_comp _ _ _

theorem range_atFraction :
    Set.range (atFraction (𝟙 (D)) F) = ((P) : Set (D)) := by
  unfold atFraction
  rw [Category.comp_id]
  exact range_puncture R F

instance isIso_punctureComparison : IsIso (punctureComparison R F) := by
  let j := atFraction (𝟙 (D)) F
  have hj : Set.range j ⊆ Set.range (P).ι := by
    rw [Opens.range_ι, show Set.range j = _ from range_atFraction R F]
  let b : Etale.mk j ⟶ testObj (P) :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift (P).ι j hj) (IsOpenImmersion.lift_fac _ _ _)
  have hm : Mono (Etale.mk j).hom := by
    change Mono (atFraction (𝟙 (D)) F)
    unfold atFraction
    rw [Category.comp_id]
    have := isOpenImmersion_SpecMap_fractionField_of_dvr R F
    infer_instance
  have h : ∀ (U : (D).Etale) [Mono U.hom] (i k : U ⟶ U), i = k := by
    intro U _ i k
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono U.hom).mp
    exact (MorphismProperty.Over.w i).trans (MorphismProperty.Over.w k).symm
  have : Mono (testObj (P)).hom := inferInstanceAs (Mono (P).ι)
  exact ⟨b, h (testObj (P)) _ _, h (Etale.mk j) _ _⟩

variable (G : Sheaf (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u + 1})

theorem topComparison_bijective (n : ℕ) :
    Function.Bijective (supportMap G (testMap (le_top : (P) ≤ ⊤))
      (puncture (𝟙 (D)) F) (punctureComparison R F) (topComparison R)
        (punctureComparison_comp R F) n) := by
  apply supportMap_bijective_of_excision
  · intro t ht
    rw [range_puncture] at ht
    exact (mem_range_testMap _ _).mpr ht
  · have : IsOpenImmersion (topComparison R).left :=
      inferInstanceAs (IsOpenImmersion (⊤ : (D).Opens).ι)
    apply uniqueFieldLifts_of_open
    rw [range_topComparison]
    exact Set.subset_univ _

/-- Excision gives the supported groups in the open-set notation. -/
def toClosedPointEquiv (n : ℕ) :
    supported (puncture (𝟙 (D)) F) G n ≃+ ClosedPointH G (closedPointOfLocal R) n :=
  AddEquiv.ofBijective (supportMap G (testMap (le_top : (P) ≤ ⊤))
    (puncture (𝟙 (D)) F) (punctureComparison R F) (topComparison R)
      (punctureComparison_comp R F) n) (topComparison_bijective R F G n)

theorem toClosedPointEquiv_connecting (n : ℕ)
    (a : cohomology (Etale.mk (atFraction (𝟙 (D)) F)) G n) :
    toClosedPointEquiv R F G (n + 1) (connecting G (puncture (𝟙 (D)) F) n a) =
      relBoundary G (le_top : (P) ≤ ⊤) n (res G (punctureComparison R F) n a) :=
  (connecting_map _ _ _ _ (punctureComparison_comp R F) a).symm

/-- Identify supported cohomology of the DVR with the direct limit over open neighbourhoods. -/
def toPointEquiv (n : ℕ) :
    supported (puncture (𝟙 (D)) F) G n ≃+ PointH G (closedPointOfLocal R).val n :=
  (toClosedPointEquiv R F G n).trans (closedPointLocalEquiv G (closedPointOfLocal R) n)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
