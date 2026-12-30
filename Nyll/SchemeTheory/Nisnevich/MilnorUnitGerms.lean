/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor
public import Mathlib.AlgebraicGeometry.Scheme

/-! # Finite families of units in the stalk of a scheme

A preimage in the structure presheaf becomes invertible on its basic
open. Both this lifting and the detection of equality are simultaneous
for all entries of a Milnor symbol, including the empty tuple. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.RingMilnor

variable {X : Scheme.{u}} {x : X} {U V W : X.Opens}

/-- Restriction of an invertible function. -/
abbrev unitRes (h : U ≤ V) : Γ(X, V)ˣ →* Γ(X, U)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

/-- The unit in the local ring determined by an invertible function. -/
abbrev unitGerm (h : x ∈ U) : Γ(X, U)ˣ →* (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x h).hom.toMonoidHom

theorem unitGerm_res (h : x ∈ U) (i : U ≤ V) (a : Γ(X, V)ˣ) :
    unitGerm h (unitRes i a) = unitGerm (i h) a := by
  apply Units.ext
  exact X.presheaf.germ_res_apply (homOfLE i) x h a.val

theorem unitRes_comp (i : U ≤ V) (j : V ≤ W) (a : Γ(X, W)ˣ) :
    unitRes i (unitRes j a) = unitRes (i.trans j) a := by
  apply Units.ext
  change X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE j).op a.val) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem exists_unitGerm (a : (X.presheaf.stalk x)ˣ) :
    ∃ (U : X.Opens) (h : x ∈ U) (b : Γ(X, U)ˣ), unitGerm h b = a := by
  obtain ⟨V, hv, f, hf⟩ := X.presheaf.exists_germ_eq a.val
  have hu : x ∈ X.basicOpen f := by
    rw [Scheme.mem_basicOpen X f x hv, hf]
    exact a.isUnit
  refine ⟨X.basicOpen f, hu, (X.toRingedSpace.isUnit_res_basicOpen f).unit, ?_⟩
  apply Units.ext
  exact (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) x hu f).trans hf

variable {ι : Type*} [Finite ι]

theorem exists_unitGerm_tuple (a : ι → (X.presheaf.stalk x)ˣ) :
    ∃ (U : X.Opens) (h : x ∈ U) (b : ι → Γ(X, U)ˣ), unitGerm h ∘ b = a := by
  choose V hv b hb using fun i => exists_unitGerm (a i)
  have h : x ∈ iInf V := by
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact hv
  refine ⟨iInf V, h, fun i => unitRes (iInf_le V i) (b i), ?_⟩
  funext i
  exact (unitGerm_res h (iInf_le V i) (b i)).trans (hb i)

theorem unitGerm_tuple_eq (h : x ∈ U) (k : x ∈ V) (a : ι → Γ(X, U)ˣ) (b : ι → Γ(X, V)ˣ)
    (he : unitGerm h ∘ a = unitGerm k ∘ b) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), unitRes i ∘ a = unitRes j ∘ b := by
  have he' (l : ι) : ∃ (T : X.Opens) (_ : x ∈ T) (i : T ≤ U) (j : T ≤ V),
      unitRes i (a l) = unitRes j (b l) := by
    obtain ⟨T, ht, i, j, e⟩ := X.presheaf.germ_eq x h k (a l).val (b l).val
      (congrArg Units.val (congrFun he l))
    exact ⟨T, ht, i.le, j.le, Units.ext e⟩
  choose T ht i j e using he'
  have hw : x ∈ iInf T := by
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact ht
  refine ⟨(U ⊓ V) ⊓ iInf T, ⟨⟨h, k⟩, hw⟩, inf_le_left.trans inf_le_left,
    inf_le_left.trans inf_le_right, ?_⟩
  funext l
  let p : (U ⊓ V) ⊓ iInf T ≤ T l := inf_le_right.trans (iInf_le T l)
  exact (unitRes_comp p (i l) (a l)).symm.trans
    ((congrArg (unitRes p) (e l)).trans (unitRes_comp p (j l) (b l)))

end AlgebraicGeometry.RingMilnor
