/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale

/-! # The small Nisnevich topology

We use the category of all étale schemes over the base. Covering sieves
are tested by lifting field-valued points without changing the field. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- The small Nisnevich topology. The field-valued point condition is
stable under pullback and only needs to be checked on residue fields. -/
def smallNisnevichTopology (X : Scheme.{u}) : GrothendieckTopology X.Etale where
  sieves U := {R | ∀ {K : Type u} [Field K] (x : Spec (.of K) ⟶ U.left),
    ∃ (V : X.Etale) (f : V ⟶ U), R f ∧ ∃ y : Spec (.of K) ⟶ V.left, y ≫ f.left = x}
  top_mem' U := by
    intro K _ x
    exact ⟨U, 𝟙 U, trivial, x, Category.comp_id _⟩
  pullback_stable' {U V R} g hR := by
    intro K _ x
    obtain ⟨W, f, hf, y, hy⟩ := hR (x ≫ g.left)
    let L := Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X
    have hp : IsPullback (pullback.fst g f).left (pullback.snd g f).left g.left f.left :=
      (IsPullback.of_hasPullback g f).map L
    refine ⟨pullback g f, pullback.fst g f, ?_, hp.lift x y hy.symm, hp.lift_fst _ _ _⟩
    change R (pullback.fst g f ≫ g)
    rw [pullback.condition]
    exact R.downward_closed hf _
  transitive' {U S} hS R hR := by
    intro K _ x
    obtain ⟨V, f, hf, y, hy⟩ := hS x
    obtain ⟨W, g, hg, z, hz⟩ := hR hf y
    refine ⟨W, g ≫ f, hg, z, ?_⟩
    change z ≫ g.left ≫ f.left = x
    rw [← Category.assoc, hz, hy]

variable {X : Scheme.{u}} {U : X.Etale} {R : Sieve U}

/-- A Nisnevich covering splits over the residue field of each point,
including each generic point. -/
theorem mem_smallNisnevichTopology_iff :
    R ∈ X.smallNisnevichTopology U ↔
      ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U), R f ∧
        ∃ y : Spec (U.left.residueField x) ⟶ V.left,
          y ≫ f.left = U.left.fromSpecResidueField x := by
  constructor
  · exact fun h x => h (U.left.fromSpecResidueField x)
  · intro h K _ a
    obtain ⟨⟨x, b⟩, rfl⟩ := (SpecToEquivOfField K U.left).symm.surjective a
    obtain ⟨V, f, hf, y, hy⟩ := h x
    refine ⟨V, f, hf, Spec.map b ≫ y, ?_⟩
    rw [Category.assoc, hy]
    rfl

/-- Every Nisnevich covering is an étale covering. -/
theorem smallNisnevichTopology_le_smallEtaleTopology (X : Scheme.{u}) :
    X.smallNisnevichTopology ≤ X.smallEtaleTopology := by
  intro U R h
  choose V f hf y hy using mem_smallNisnevichTopology_iff.mp h
  apply GrothendieckTopology.superset_covering _ (S := Sieve.ofArrows V f)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact hf
  apply ofArrows_mem_smallEtaleTopology_iff _ |>.mpr
  apply Set.eq_univ_of_forall
  intro x
  let t := IsLocalRing.closedPoint (U.left.residueField x)
  refine Set.mem_iUnion.mpr ⟨x, y x t, ?_⟩
  change (y x ≫ (f x).left) t = x
  rw [hy]
  exact fromSpecResidueField_apply x t

end AlgebraicGeometry.Scheme
