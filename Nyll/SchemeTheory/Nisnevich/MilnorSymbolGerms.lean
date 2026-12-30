/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorUnitGerms
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # Milnor symbols in the Zariski stalk

A tuple of units in the local ring determines a germ of a Milnor
symbol. Detecting equality of finite families on a common open makes
this germ independent of representatives. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.RingMilnor

variable {X : Scheme.{u}} {x : X} {U V W : X.Opens}
variable {d : ℕ}

/-- The presheaf of Milnor groups on Zariski opens. -/
abbrev symbolsPresheaf (X : Scheme.{u}) (d : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of X) :=
  X.presheaf ⋙ symbolsFunctor d

/-- Taking germs of Milnor classes. -/
abbrev symbolsGerm (h : x ∈ U) (d : ℕ) :
    K Γ(X, U) d →+ (symbolsPresheaf X d).stalk x :=
  ((symbolsPresheaf X d).germ U x h).hom

theorem symbolsGerm_res (h : x ∈ U) (i : U ≤ V) (a : K Γ(X, V) d) :
    symbolsGerm h d (map (X.presheaf.map (homOfLE i).op).hom d a) =
      symbolsGerm (i h) d a :=
  (symbolsPresheaf X d).germ_res_apply (homOfLE i) x h a

theorem symbolsGerm_res_symbol (h : x ∈ U) (i : U ≤ V) (a : Fin d → Γ(X, V)ˣ) :
    symbolsGerm h d (symbol (unitRes i ∘ a)) = symbolsGerm (i h) d (symbol a) := by
  rw [← symbolsGerm_res h i (symbol a), map_symbol]

/-- Comparison to the Milnor group of the local ring, induced by the colimit cone. -/
def stalkToMilnor (x : X) (d : ℕ) :
    (symbolsPresheaf X d).stalk x →+ K (X.presheaf.stalk x) d :=
  (colimit.post ((OpenNhds.inclusion x).op ⋙ X.presheaf) (symbolsFunctor d)).hom

theorem stalkToMilnor_germ (h : x ∈ U) (a : K Γ(X, U) d) :
    stalkToMilnor x d (symbolsGerm h d a) = map (X.presheaf.germ U x h).hom d a :=
  ConcreteCategory.congr_hom
    (colimit.ι_post ((OpenNhds.inclusion x).op ⋙ X.presheaf) (symbolsFunctor d)
      (op ⟨U, h⟩)) a

theorem exists_symbolGerm (a : Fin d → (X.presheaf.stalk x)ˣ) :
    ∃ c : (symbolsPresheaf X d).stalk x, ∀ (U : X.Opens) (h : x ∈ U) (b : Fin d → Γ(X, U)ˣ),
      unitGerm h ∘ b = a → c = symbolsGerm h d (symbol b) := by
  obtain ⟨V, hv, b, rfl⟩ := exists_unitGerm_tuple a
  refine ⟨symbolsGerm hv d (symbol b), ?_⟩
  intro U h c hc
  obtain ⟨W, hw, i, j, he⟩ := unitGerm_tuple_eq hv h b c hc.symm
  exact ((symbolsGerm_res_symbol hw i b).symm.trans
    (congrArg (fun b => symbolsGerm hw d (symbol b)) he)).trans (symbolsGerm_res_symbol hw j c)

/-- A local symbol represented on a sufficiently small open. -/
def symbolGerm (a : Fin d → (X.presheaf.stalk x)ˣ) : (symbolsPresheaf X d).stalk x :=
  (exists_symbolGerm a).choose

theorem symbolGerm_unitGerm (h : x ∈ U) (a : Fin d → Γ(X, U)ˣ) :
    symbolGerm (unitGerm h ∘ a) = symbolsGerm h d (symbol a) :=
  (exists_symbolGerm _).choose_spec U h a rfl

end AlgebraicGeometry.RingMilnor
