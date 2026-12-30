/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorStalk
public import Nyll.SchemeTheory.Nisnevich.GenericSections
public import Nyll.SchemeTheory.Nisnevich.MilnorOpenSections

/-! # The generic local term of the Milnor sheaf

For an integral scheme the generic term in degree zero identifies
canonically with the Milnor group of the function field. The comparison
is characterized on every Zariski representative. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} {U V : X.Opens} {d : ℕ}

local notation "F" => absolute (symbolsFunctor d) X

variable [IsIntegral X]

local notation "η" => genericPoint X

/-- A class over an open gives a class of the Nisnevich sheaf at the generic point. -/
def milnorPointClass (h : η ∈ U) (d : ℕ) :
    K Γ(X, U) d →+ PointH (absolute (symbolsFunctor d) X) (η) 0 :=
  (genericSection _ U h).comp (milnorOpenSection U d)

theorem milnorPointClass_res (h : η ∈ U) (i : U ≤ V) (a : K Γ(X, V) d) :
    milnorPointClass h d (RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d a) =
      milnorPointClass (i h) d a := by
  rw [milnorPointClass, AddMonoidHom.comp_apply, ← milnorOpenSection_res, genericSection_res]
  rfl

theorem exists_milnorPointClass (a : PointH (F) (η) 0) :
    ∃ (U : X.Opens) (h : η ∈ U) (b : K Γ(X, U) d), milnorPointClass h d b = a := by
  obtain ⟨U, hu, s, rfl⟩ := exists_genericSection a
  obtain ⟨V, hv, i, b, hb⟩ := exists_milnorOpenSection hu s
  exact ⟨V, hv, b, (congrArg (genericSection (F) V hv) hb).trans (genericSection_res hv i s)⟩

theorem milnorPointClass_eq_zero_iff (h : η ∈ U) (a : K Γ(X, U) d) :
    milnorPointClass h d a = 0 ↔ RingMilnor.map (X.presheaf.germ U (η) h).hom d a = 0 := by
  constructor
  · intro ha
    obtain ⟨V, hv, i, hi⟩ :=
      (genericSection_eq_zero_iff h (milnorOpenSection U d a)).mp ha
    rw [milnorOpenSection_res] at hi
    exact (milnorGerm_res hv i a).symm.trans
      ((milnorGerm_eq_zero_iff hv _).mpr (milnorOpenSection_eventually_zero hv _ hi))
  · intro ha
    obtain ⟨V, hv, i, hi⟩ := (milnorGerm_eq_zero_iff h a).mp ha
    rw [← milnorPointClass_res hv i a, hi, map_zero]

theorem milnorPointClass_eq (h : η ∈ U) (k : η ∈ V) (a : K Γ(X, U) d) (b : K Γ(X, V) d)
    (he : RingMilnor.map (X.presheaf.germ U (η) h).hom d a =
      RingMilnor.map (X.presheaf.germ V (η) k).hom d b) :
    milnorPointClass h d a = milnorPointClass k d b := by
  obtain ⟨W, hw, i, j, e⟩ := milnorGerm_eq h k a b he
  rw [← milnorPointClass_res hw i a, ← milnorPointClass_res hw j b, e]

theorem exists_milnorGenericValue (a : K X.functionField d) :
    ∃ c : PointH (F) (η) 0, ∀ (U : X.Opens) (h : η ∈ U) (b : K Γ(X, U) d),
      RingMilnor.map (X.presheaf.germ U (η) h).hom d b = a → c = milnorPointClass h d b := by
  obtain ⟨V, k, b, rfl⟩ := exists_milnorGerm (η) a
  exact ⟨milnorPointClass k d b, fun _ h c hc => milnorPointClass_eq k h b c hc.symm⟩

/-- Realize a function-field class on a sufficiently small open. -/
def milnorGenericValue (a : K X.functionField d) : PointH (F) (η) 0 :=
  (exists_milnorGenericValue a).choose

theorem milnorGenericValue_germ (h : η ∈ U) (a : K Γ(X, U) d) :
    milnorGenericValue (X := X) (RingMilnor.map (X.presheaf.germ U (η) h).hom d a) =
      milnorPointClass h d a :=
  (exists_milnorGenericValue _).choose_spec U h a rfl

/-- Functions represented by sums of symbols give a homomorphism on the Milnor group. -/
def milnorGenericLift (X : Scheme.{u}) [IsIntegral X] (d : ℕ) :
    K X.functionField d →+ PointH (absolute (symbolsFunctor d) X) (genericPoint X) 0 where
  toFun := milnorGenericValue
  map_zero' := by
    have he := milnorGenericValue_germ (X := X) (U := ⊤) trivial (0 : K Γ(X, ⊤) d)
    rwa [map_zero, map_zero] at he
  map_add' a b := by
    obtain ⟨U, h, c, rfl⟩ := exists_milnorGerm (genericPoint X) a
    obtain ⟨V, k, e, rfl⟩ := exists_milnorGerm (genericPoint X) b
    have hw : genericPoint X ∈ U ⊓ V := ⟨h, k⟩
    rw [← milnorGerm_res hw inf_le_left c, ← milnorGerm_res hw inf_le_right e,
      ← map_add, milnorGenericValue_germ, milnorGenericValue_germ, milnorGenericValue_germ, map_add]

theorem milnorGenericLift_bijective (X : Scheme.{u}) [IsIntegral X] (d : ℕ) :
    Function.Bijective (milnorGenericLift X d) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨U, h, b, rfl⟩ := exists_milnorGerm (genericPoint X) a
    exact (milnorPointClass_eq_zero_iff h b).mp ((milnorGenericValue_germ h b).symm.trans ha)
  · intro c
    obtain ⟨U, h, b, rfl⟩ := exists_milnorPointClass c
    exact ⟨_, milnorGenericValue_germ h b⟩

/-- Generic local cohomology in degree zero as Milnor K-theory of the function field. -/
def milnorGenericEquiv (X : Scheme.{u}) [IsIntegral X] (d : ℕ) :
    PointH (absolute (symbolsFunctor d) X) (genericPoint X) 0 ≃+ K X.functionField d :=
  (AddEquiv.ofBijective _ (milnorGenericLift_bijective X d)).symm

theorem milnorGenericEquiv_symm_germ (h : η ∈ U) (a : K Γ(X, U) d) :
    (milnorGenericEquiv X d).symm (RingMilnor.map (X.presheaf.germ U (η) h).hom d a) =
      milnorPointClass h d a :=
  milnorGenericValue_germ h a

theorem milnorGenericEquiv_section (h : η ∈ U) (a : K Γ(X, U) d) :
    milnorGenericEquiv X d (genericSection (F) U h (milnorOpenSection U d a)) =
      RingMilnor.map (X.presheaf.germ U (η) h).hom d a :=
  (milnorGenericEquiv X d).eq_symm_apply.mp (milnorGenericEquiv_symm_germ h a).symm

end AlgebraicGeometry.Scheme.Nisnevich
