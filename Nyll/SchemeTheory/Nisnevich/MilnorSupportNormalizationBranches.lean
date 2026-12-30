/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationPoint
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveApproximation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Simultaneous lifting through all branches of a finite normalization

Each tuple of branch classes of positive weight is represented by a
single rational Milnor class on the original curve. Consequently
pullback on point groups from a henselian local curve is surjective.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] smallNisnevichGrothendieck

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
    (hdY : height (genericPoint Y) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (f : Y ⟶ X) (hf : DenseRange f)
    (x : closedPoints X) {d : ℕ}

local notation "J" => I.comap f
local notation "hj" => comap_avoids_generic I f hf hi
local notation "B" => {y : closedPoints Y // f y.val = x.val}

omit [IsIntegral X] [IsIntegral Y] [IsNoetherian Y] in
theorem finite_normalization_branches [LocallyQuasiFinite f] [QuasiCompact f] :
    Finite (B) := by
  have := (f.finite_preimage_singleton x.val).to_subtype
  exact Finite.of_injective (fun y : (B) => (⟨y.val.val, y.property⟩ : f ⁻¹' {x.val}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : f ⁻¹' {x.val} => t.val) h)))

/-- Simultaneous reduction to local cohomology on the normalization, for
a possibly singular or nonhenselian source. -/
def normalizationSymbols (d : ℕ) :
    K X.functionField d ⧸ stalkCongruence I x.val d →+
      ∀ y : (B), PointH (relative (symbolsFunctor d) (J)) y.val.val 1 :=
  AddMonoidHom.pi fun y => branchSymbolToPoint hdY I hi f hf x y.val y.property d

theorem normalizationSymbols_mk (a : K X.functionField d) (y : (B)) :
    normalizationSymbols hdY I hi f hf x d (QuotientAddGroup.mk a) y =
      curveRelativeDifferential hdY (hj) d (RingMilnor.map (f.denseFieldMap hf) d a) y.val :=
  rfl

variable [IsNormal Y] [Y.IsSeparated] [LocallyQuasiFinite f] [QuasiCompact f]

theorem normalizationSymbols_surjective (hb : IsBirational f) (hn : 0 < d) :
    Function.Surjective (normalizationSymbols hdY I hi f hf x d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := finite_normalization_branches f x
  intro b
  choose a ha using fun y : (B) =>
    (singularPointMap_bijective_of_normal hdY (J) (hj) y.val hn).surjective (b y)
  obtain ⟨c, hc⟩ := curveDiagonal_surjective hdY (fun y : (B) => y.val)
    Subtype.val_injective (fun y => (J).stalkIdeal y.val.val)
    (fun y => stalkIdeal_ne_bot_of_generic (J) (hj) y.val.val) n a
  obtain ⟨t, rfl⟩ := (map_bijective (n + 1) (f.denseFieldMap hf)
    (denseFieldMap_bijective_of_birational f hf hb)).surjective c
  refine ⟨QuotientAddGroup.mk t, funext fun y => ?_⟩
  exact (congrArg (singularPointMap hdY (J) (hj) y.val (n + 1))
    (congrFun hc y)).trans (ha y)

variable [IsNoetherian X] (hdX : height (genericPoint X) = 1)
    {R : Type u} [CommRing R] [HenselianLocalRing R] (e : Spec (.of R) ≅ X)

include hdX e in
theorem branchPointMap_simultaneously_surjective (hb : IsBirational f) (hn : 0 < d) :
    Function.Surjective (fun a => fun y : (B) =>
      branchPointMap hdY I hi f hf x y.val y.property hdX e hn a) :=
  (normalizationSymbols_surjective hdY I hi f hf x hb hn).comp
    (henselianCurvePointEquiv hdX I hi x e hn).surjective

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
