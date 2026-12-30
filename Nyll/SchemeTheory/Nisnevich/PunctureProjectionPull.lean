/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePairPull
public import Nyll.SchemeTheory.Nisnevich.PunctureComponent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedMap

/-! # Locality of pullback on the supported components of a puncture

An étale chart can split a branch. Its component at a branch
upstairs depends only on the component at the image downstairs.
We isolate the upstairs branch after shrinking around its generic
point, so no hypothesis on the residue extension there is needed. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {P : X.Etale} {D E L H : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

variable [IsIntegral X] [IsIntegral P.left] [NoetherianSpace X] [NoetherianSpace P.left]
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)
    (q : Branch y) {Q : Pair (schemeMap P y)}

omit [NoetherianSpace X] [NoetherianSpace P.left] in
theorem projectNear_chart (i : U ≤ Q.upper ⊓ awayPoint (schemeMap P y))
    (j : U ⊓ awayPoint (schemeMap P q.val) ≤ Q.lower)
    (r : D ≤ (Q.chart c).upper ⊓ awayPoint y)
    (k : D ≤ P.hom ⁻¹ᵁ U) (l : D ⊓ awayPoint q.val ≤ P.hom ⁻¹ᵁ (U ⊓ awayPoint (schemeMap P q.val)))
    (a : PairH F Q n) :
    projectNear q G (Q.chart c) r (fun _ h => j (l h)) n (chartPair t c Q n a) =
      chartRelative t inf_le_left inf_le_left l k n
        (projectNear (q.map (schemeMap P)) F Q i j n a) :=
  (chartRelative_res t (Q.chart c).le Q.le le_rfl (chart_puncture c le_rfl)
    inf_le_left inf_le_left l k (fun _ h => j (l h)) r j i a).symm

omit [NoetherianSpace X] in
include he in
theorem project_chart_eq_zero (h : schemeMap P q.val ∈ U)
    (i : U ≤ Q.upper ⊓ awayPoint (schemeMap P y))
    (j : U ⊓ awayPoint (schemeMap P q.val) ≤ Q.lower) (a : PairH F Q n)
    (hz : projectNear (q.map (schemeMap P)) F Q i j n a = 0) :
    project q he G (Q.chart c) n (chartPair t c Q n a) = 0 := by
  let p := q.map (schemeMap P)
  have hg : genericPoint X ∈ U ⊓ awayPoint p.val :=
    ⟨(genericPoint_specializes p.val).mem_open U.isOpen h,
      generic_away_of_positive (by rw [p.property.2]; decide)⟩
  let T : Pair (schemeMap P y) :=
    ⟨Q.upper, U ⊓ awayPoint p.val, Q.mem, hg, inf_le_left.trans i⟩
  obtain ⟨E, hE, r, s⟩ := q.exists_projection he (T.chart c)
  let D := E ⊓ P.hom ⁻¹ᵁ U
  have hD : q.val ∈ D := ⟨hE, h⟩
  have k : D ≤ P.hom ⁻¹ᵁ U := inf_le_right
  have l : D ⊓ awayPoint q.val ≤ P.hom ⁻¹ᵁ (U ⊓ awayPoint (schemeMap P q.val)) :=
    (inf_le_inf_right _ inf_le_left).trans s
  have rD : D ≤ (Q.chart c).upper ⊓ awayPoint y := inf_le_left.trans r
  rw [project_apply q he hD rD (fun _ hy => j (l hy)),
    projectNear_chart t c q i j _ k l, hz]
  exact (congrArg (pointClass G q.val hD n)
    (map_zero (chartRelative t inf_le_left inf_le_left l k n))).trans (map_zero _)

theorem component_pairPull_eq_zero (a : PairGerm F (schemeMap P y) n)
    (ha : component (q.map (schemeMap P)) hd F n a = 0) :
    component q he G n (pairPull t c n a) = 0 := by
  obtain ⟨Q, b, rfl⟩ := exists_pairClass hd a
  let p := q.map (schemeMap P)
  obtain ⟨U, h, i, j⟩ := p.exists_projection hd Q
  rw [component_class, project_apply p hd h i j, pointClass_eq_zero_iff] at ha
  obtain ⟨V, hv, k, hk⟩ := ha
  rw [projectNear_res] at hk
  rw [pairPull_class, component_class]
  exact project_chart_eq_zero t c he q hv _ _ b hk

theorem component_pairPull_congr {a b : PairGerm F (schemeMap P y) n}
    (ha : component (q.map (schemeMap P)) hd F n a = component (q.map (schemeMap P)) hd F n b) :
    component q he G n (pairPull t c n a) = component q he G n (pairPull t c n b) := by
  have hz := component_pairPull_eq_zero t c hd he q (a - b) (by rw [map_sub, ha, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at hz

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
