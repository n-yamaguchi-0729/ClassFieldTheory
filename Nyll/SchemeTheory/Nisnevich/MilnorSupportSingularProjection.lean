/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeComponent

/-! # Extending relative symbols through a possibly singular curve point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {d : ℕ} (I : X.IdealSheafData) (x : X)

local notation "𝓖" => relative (symbolsFunctor d) I

private theorem closed_open_empty (A : X.Opens) (hA : A ≤ I.support.compl) :
    IsEmpty ((closedFibre I).obj (testObj A)) := by
  refine ⟨fun z => ?_⟩
  let b := pullback.snd A.ι I.subschemeι
  let c := pullback.fst A.ι I.subschemeι
  have he : A.ι (c z) = I.subschemeι (b z) :=
    congrArg (fun f : pullback A.ι I.subschemeι ⟶ X => f z) pullback.condition
  have h : A.ι (c z) ∈ Set.range I.subschemeι := ⟨b z, he.symm⟩
  rw [I.range_subschemeι] at h
  exact hA (c z).property h

/-- A congruence germ extends to a genuine section of the relative sheaf
near the given point, including when the local ring is singular. -/
theorem exists_relativeOpen_germ (a : K (X.presheaf.stalk x) d)
    (ha : a ∈ congruence (I.stalkIdeal x) d) :
    ∃ (D : X.Opens) (h : x ∈ D) (b : K Γ(X, D) d) (s : (𝓖).obj.obj (op (testObj D))),
      RingMilnor.map (X.presheaf.germ D x h).hom d b = a ∧
      forgetCongruence I _ d s = milnorOpenSection D d b := by
  by_cases hx : x ∈ I.support
  · have h : x ∈ I.subschemeι.ker.support := by rwa [I.ker_subschemeι]
    have hc : a ∈ congruence (I.subschemeι.ker.stalkIdeal x) d := by rwa [I.ker_subschemeι]
    obtain ⟨D, hD, b, hb, hb'⟩ := exists_zero_reduction_germ I.subschemeι x h a hc
    obtain ⟨s, hs⟩ := exists_relative_of_reduction_zero I _ (closed_open_reduction_zero I D b hb')
    exact ⟨D, hD, b, s, hb, hs⟩
  obtain ⟨A, hA, b, rfl⟩ := exists_milnorGerm x a
  let D := A ⊓ I.support.compl
  have hD : x ∈ D := ⟨hA, hx⟩
  let i := (inf_le_left : D ≤ A)
  let c := RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d b
  have : IsEmpty ((closedFibre I).obj (testObj D)) := closed_open_empty I D inf_le_right
  have : Subsingleton (K Γ((closedFibre I).obj (testObj D), ⊤) d) :=
    RingMilnor.subsingleton_of_subsingleton d
  obtain ⟨s, hs⟩ := exists_relative_of_reduction_zero (U := testObj D) I
    (RingMilnor.map D.topIso.inv.hom d c) (Subsingleton.elim _ _)
  exact ⟨D, hD, c, s, milnorGerm_res hD i b, hs⟩

variable {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (z : closedPoints X)

omit [IsIntegral X] [NoetherianSpace X] in
theorem projection_fromFinite_zero {S : Finset (closedPoints X)} (hz : z ∉ S)
    {n : ℕ} (a : FiniteSupportH G S n) : projection G z n (fromFinite G S n a) = 0 := by
  have h : (projection G z n).comp (fromFinite G S n) = 0 := by
    apply finiteSupport_ext
    intro w hw b
    rw [AddMonoidHom.comp_apply, fromFinite_pointSupport,
      projection_pointIn_of_ne (show z ≠ w from fun e => hz (e ▸ hw))]
    rfl
  exact DFunLike.congr_fun h a

theorem projection_pointBoundary_zero_of_section {A : X.Opens} (hz : z.val ∈ A)
    (h : genericPoint X ∈ A) (s : G.obj.obj (op (testObj A))) :
    projection G z 1 (pointBoundary G (genericOne hd) 0 (genericSection G A h s)) = 0 := by
  classical
  obtain ⟨S, hS⟩ := (genericOne hd).exists_punctured_subset h
  have i : punctured (S.erase z) ≤ A := by
    intro y hy
    by_cases e : y = z.val
    · exact e.symm ▸ hz
    have he : y ∈ punctured S := by
      rw [mem_punctured]
      intro w hw
      by_cases h' : w = z
      · exact h'.symm ▸ Ne.symm e
      exact (mem_punctured _ _).mp hy w (Finset.mem_erase.mpr ⟨h', hw⟩)
    rcases hS he with h' | h'
    · exact h'
    exact ((mem_awayPoint _ _).mp h' (genericPoint_specializes y)).elim
  have ht : genericPoint X ∈ punctured (S.erase z) := (genericOne hd).mem_punctured _
  rw [← genericSection_res ht i, pointBoundary_genericSection]
  exact projection_fromFinite_zero z (Finset.notMem_erase _ _) _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
