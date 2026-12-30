/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceLift
public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor
public import Nyll.SchemeTheory.Nisnevich.OpenTest
public import Nyll.SchemeTheory.Nisnevich.Relative
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! # Local surjectivity of Milnor reduction

On each étale test scheme the closed fibre is a closed immersion.
Simultaneously lifting a finite tuple of units gives a lift of its
symbol on a Zariski neighbourhood. The sections admitting local lifts
form a subgroup, so the symbol presentation suffices in every degree. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

variable {X : Scheme.{u}}

section Sections

variable {F G : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}}

/-- The subgroup of presheaf sections lifting on a Nisnevich covering. -/
def locallyLiftable (J : GrothendieckTopology X.Etale) (f : F ⟶ G) (V : X.Etale) :
    AddSubgroup (G.obj (op V)) where
  carrier := {s | Presheaf.imageSieve f (U := V) s ∈ J V}
  zero_mem' := by
    change Presheaf.imageSieve f (U := V) 0 ∈ J V
    rw [← map_zero (f.app (op V)).hom, Presheaf.imageSieve_app]
    exact J.top_mem V
  add_mem' := by
    intro a b ha hb
    refine J.superset_covering ?_
      (J.intersection_covering ha hb)
    rintro W g ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨x + y, ?_⟩
    rw [map_add, hx, hy, map_add]
  neg_mem' := by
    intro a ha
    refine J.superset_covering ?_ ha
    rintro W g ⟨x, hx⟩
    exact ⟨-x, by rw [map_neg, hx, map_neg]⟩

end Sections

variable (I : X.IdealSheafData) (n : ℕ)

/-- The presheaf on the test family used to construct the Milnor sheaf. -/
abbrev milnorSections (P : X.Etale ⥤ Scheme.{u}) :=
  P.op ⋙ Scheme.Γ ⋙ symbolsFunctor n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Restriction to the actual scheme-theoretic fibre before sheafification. -/
def milnorReduction : milnorSections n (underlying X) ⟶ milnorSections n (closedFibre I) :=
  Functor.whiskerRight (NatTrans.op (closedι I)) _

theorem locallyLiftable_symbol (V : X.Etale)
    (a : Fin n → Γ((closedFibre I).obj V, ⊤)ˣ) :
    ULift.up (symbol a) ∈ locallyLiftable X.smallNisnevichTopology (milnorReduction I n) V := by
  apply mem_smallNisnevichTopology_iff.mpr
  intro x
  have : IsClosedImmersion ((closedι I).app V) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst V.hom I.subschemeι))
  obtain ⟨D, hx, b, hb⟩ := exists_unitTuple_lift ((closedι I).app V) a x
  let j := openInclusion V D
  have : IsOpenImmersion j.left := openInclusion_isOpenImmersion V D
  have hr : Set.range (V.left.fromSpecResidueField x) ⊆ Set.range j.left := by
    rw [range_fromSpecResidueField]
    change {x} ⊆ Set.range D.ι
    rw [Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hx
  refine ⟨openTest V D, j, ⟨ULift.up (symbol b), ?_⟩, IsOpenImmersion.lift _ _ hr,
    IsOpenImmersion.lift_fac _ _ hr⟩
  let i : (closedFibre I).obj (openTest V D) ⟶ D.toScheme := (closedι I).app (openTest V D)
  let p := (closedFibre I).map j
  have h : i ≫ D.ι = p ≫ (closedι I).app V := ((closedι I).naturality j).symm
  exact congrArg ULift.up ((map_symbol i.appTop.hom b).trans
    ((congrArg symbol (hb i p h)).trans (map_symbol p.appTop.hom a).symm))

/-- This proves the lifting property on the presheaves without any
finiteness, smoothness or reducedness requirement on the base. -/
theorem isLocallySurjective_milnorReduction :
    Presheaf.IsLocallySurjective X.smallNisnevichTopology (milnorReduction I n) := by
  constructor
  intro V s
  let H := locallyLiftable X.smallNisnevichTopology (milnorReduction I n) V
  let u : K Γ((closedFibre I).obj V, ⊤) n →+ (milnorSections n (closedFibre I)).obj (op V) :=
    AddEquiv.ulift.symm.toAddMonoidHom
  have he : (QuotientAddGroup.mk' H).comp u = 0 := by
    apply hom_ext
    intro a
    exact (QuotientAddGroup.eq_zero_iff _).mpr (locallyLiftable_symbol I n V a)
  change s ∈ H
  exact (QuotientAddGroup.eq_zero_iff s).mp (DFunLike.congr_fun he s.down)

end AlgebraicGeometry.Scheme.Nisnevich
