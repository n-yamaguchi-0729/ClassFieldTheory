/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSymbolGerms

/-! # Milnor K-theory commutes with Zariski stalks

All the relations among classical Milnor symbols descend to a
neighbourhood. In particular an arbitrary local Milnor class lifts,
and vanishing is detected after shrinking. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.RingMilnor

variable {X : Scheme.{u}} {x : X} {U V W : X.Opens}
variable {d : ℕ}

theorem symbolGerm_mul (a : Fin d → (X.presheaf.stalk x)ˣ)
    (i : Fin d) (u v : (X.presheaf.stalk x)ˣ) :
    symbolGerm (Function.update a i (u * v)) =
      symbolGerm (Function.update a i u) + symbolGerm (Function.update a i v) := by
  let c : Fin d ⊕ Bool → (X.presheaf.stalk x)ˣ := Sum.elim a fun l => if l then u else v
  obtain ⟨U, h, b, hb⟩ := exists_unitGerm_tuple c
  have ha : unitGerm h ∘ (b ∘ Sum.inl) = a := funext fun j => congrFun hb (.inl j)
  have hu : unitGerm h (b (.inr true)) = u := congrFun hb (.inr true)
  have hv : unitGerm h (b (.inr false)) = v := congrFun hb (.inr false)
  rw [← ha, ← hu, ← hv, ← map_mul, ← Function.comp_update (unitGerm h),
    ← Function.comp_update (unitGerm h), ← Function.comp_update (unitGerm h),
    symbolGerm_unitGerm, symbolGerm_unitGerm, symbolGerm_unitGerm, symbol_mul, map_add]

theorem symbolGerm_steinberg (a : Fin d → (X.presheaf.stalk x)ˣ)
    (i j : Fin d) (hij : i ≠ j) (he : (a i).val + (a j).val = 1) : symbolGerm a = 0 := by
  obtain ⟨U, h, b, rfl⟩ := exists_unitGerm_tuple a
  have hsum : X.presheaf.germ U x h ((b i).val + (b j).val) =
      X.presheaf.germ U x h 1 := by
    rw [map_add, map_one]
    exact he
  obtain ⟨W, hw, k, l, e⟩ := X.presheaf.germ_eq x h h _ _ hsum
  rw [map_add, map_one] at e
  have h' : (unitRes k.le (b i)).val + (unitRes k.le (b j)).val = 1 := e
  rw [symbolGerm_unitGerm, ← symbolsGerm_res_symbol hw k.le b, symbol_steinberg _ i j hij h',
    map_zero]

/-- Send a Milnor class of the local ring to its germ on the scheme. -/
def milnorToStalk (x : X) (d : ℕ) :
    K (X.presheaf.stalk x) d →+ (symbolsPresheaf X d).stalk x :=
  descend symbolGerm symbolGerm_mul symbolGerm_steinberg (fun _ h => (zero_ne_one h).elim)

theorem milnorToStalk_symbol (a : Fin d → (X.presheaf.stalk x)ˣ) :
    milnorToStalk x d (symbol a) = symbolGerm a :=
  descend_symbol _ _ _ _ _

theorem milnorToStalk_map (h : x ∈ U) (a : K Γ(X, U) d) :
    milnorToStalk x d (map (X.presheaf.germ U x h).hom d a) = symbolsGerm h d a := by
  have e : (milnorToStalk x d).comp (map (X.presheaf.germ U x h).hom d) = symbolsGerm h d := by
    apply hom_ext
    intro b
    rw [AddMonoidHom.comp_apply, map_symbol, milnorToStalk_symbol]
    exact symbolGerm_unitGerm h b
  exact DFunLike.congr_fun e a

theorem stalkToMilnor_milnorToStalk (a : K (X.presheaf.stalk x) d) :
    stalkToMilnor x d (milnorToStalk x d a) = a := by
  have e : (stalkToMilnor x d).comp (milnorToStalk x d) = AddMonoidHom.id _ := by
    apply hom_ext
    intro b
    obtain ⟨U, h, c, rfl⟩ := exists_unitGerm_tuple b
    rw [AddMonoidHom.comp_apply, milnorToStalk_symbol, symbolGerm_unitGerm, stalkToMilnor_germ,
      map_symbol]
    rfl
  exact DFunLike.congr_fun e a

/-- The stalk of the classical Milnor presheaf is the Milnor group of the stalk. -/
def stalkEquiv (x : X) (d : ℕ) :
    (symbolsPresheaf X d).stalk x ≃+ K (X.presheaf.stalk x) d :=
  { stalkToMilnor x d with
    invFun := milnorToStalk x d
    left_inv := fun a => by
      obtain ⟨U, h, b, rfl⟩ := (symbolsPresheaf X d).exists_germ_eq a
      exact (congrArg (milnorToStalk x d) (stalkToMilnor_germ h b)).trans (milnorToStalk_map h b)
    right_inv := stalkToMilnor_milnorToStalk }

end AlgebraicGeometry.RingMilnor

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

variable {X : Scheme.{u}} {x : X} {U V : X.Opens} {d : ℕ}

theorem exists_milnorGerm (x : X) (a : K (X.presheaf.stalk x) d) :
    ∃ (U : X.Opens) (h : x ∈ U) (b : K Γ(X, U) d), map (X.presheaf.germ U x h).hom d b = a := by
  obtain ⟨U, h, b, hb⟩ := (symbolsPresheaf X d).exists_germ_eq (milnorToStalk x d a)
  refine ⟨U, h, b, ?_⟩
  exact (stalkToMilnor_germ h b).symm.trans
    ((congrArg (stalkToMilnor x d) hb).trans (stalkToMilnor_milnorToStalk a))

theorem milnorGerm_res (h : x ∈ U) (i : U ≤ V) (a : K Γ(X, V) d) :
    map (X.presheaf.germ U x h).hom d (map (X.presheaf.map (homOfLE i).op).hom d a) =
      map (X.presheaf.germ V x (i h)).hom d a := by
  rw [← stalkToMilnor_germ, symbolsGerm_res, stalkToMilnor_germ]

theorem milnorGerm_eq (h : x ∈ U) (k : x ∈ V) (a : K Γ(X, U) d) (b : K Γ(X, V) d)
    (he : map (X.presheaf.germ U x h).hom d a = map (X.presheaf.germ V x k).hom d b) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V),
      map (X.presheaf.map (homOfLE i).op).hom d a =
        map (X.presheaf.map (homOfLE j).op).hom d b := by
  have h' : symbolsGerm h d a = symbolsGerm k d b := by
    rw [← milnorToStalk_map, ← milnorToStalk_map, he]
  obtain ⟨W, hw, i, j, e⟩ := (symbolsPresheaf X d).germ_eq x h k a b h'
  exact ⟨W, hw, i.le, j.le, e⟩

theorem milnorGerm_eq_zero_iff (h : x ∈ U) (a : K Γ(X, U) d) :
    map (X.presheaf.germ U x h).hom d a = 0 ↔
      ∃ (V : X.Opens) (_ : x ∈ V) (i : V ≤ U), map (X.presheaf.map (homOfLE i).op).hom d a = 0 := by
  constructor
  · intro ha
    obtain ⟨W, hw, i, j, e⟩ := milnorGerm_eq h h a 0 (ha.trans (map_zero _).symm)
    exact ⟨W, hw, i, e.trans (map_zero _)⟩
  · rintro ⟨V, hv, i, hi⟩
    rw [← milnorGerm_res hv i a, hi, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich
