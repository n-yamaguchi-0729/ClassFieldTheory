/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedMap
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSymbol

/-! # Pullback of branch functions from local equations

The map from the local ring to the residue field of a branch is
specialization followed by reduction. It is compatible both with
pullback and with the corresponding localization at a height-one prime.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor RingMilnor.Surface

variable {X Y : Scheme.{u}} {x : X}

/-- Evaluate an element of the local ring at the generic point of the branch. -/
def eval (q : Branch x) : X.presheaf.stalk x →+* X.residueField q.val :=
  (IsLocalRing.residue _).comp (X.presheaf.stalkSpecializes q.property.1).hom

theorem eval_ne_zero_iff (q : Branch x) (a : X.presheaf.stalk x) :
    q.eval a ≠ 0 ↔ a ∉ q.prime.val.asIdeal := by
  suffices ∀ (p : HeightOnePrime (X.presheaf.stalk x)),
      heightOnePrimeEquivCoheightOneGenerization x p = q →
      (q.eval a ≠ 0 ↔ a ∉ p.val.asIdeal) from this _ q.point_prime
  intro p e
  subst q
  exact (residue_ne_zero_iff_isUnit _).trans (isUnit_specializes_iff x p a)

/-- The degree-one symbol of a local function nonzero on the branch. -/
def germSymbol (q : Branch x) (a : X.presheaf.stalk x) (ha : a ∉ q.prime.val.asIdeal) :
    K (X.residueField q.val) 1 :=
  symbol (fun _ : Fin 1 => Units.mk0 (q.eval a) ((q.eval_ne_zero_iff a).mpr ha))

private theorem transport_symbol_val {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (s : Fin 1 → Aˣ) :
    ((((symbolsEquiv e 1).trans (unitsEquiv B)) (symbol s)).toMul : B) = e (s 0) := by
  rw [AddEquiv.trans_apply, symbolsEquiv_apply, map_symbol]
  exact congrArg (fun z : Additive Bˣ => (z.toMul : B))
    (toUnits_symbol (Units.map e.toRingHom.toMonoidHom ∘ s))

private theorem unitOfPrime_symbol_val (q : Branch x)
    (p : HeightOnePrime (X.presheaf.stalk x))
    (h : heightOnePrimeEquivCoheightOneGenerization x p = q)
    (a : X.presheaf.stalk x) (s : Fin 1 → (X.residueField q.val)ˣ)
    (hs : (s 0 : X.residueField q.val) = q.eval a) :
    ((q.unitOfPrime p h (symbol s)).toMul : Kappa p) =
      algebraMap (X.presheaf.stalk x) (Kappa p) a := by
  subst q
  refine (transport_symbol_val (ResidueField.mapEquiv (stalkPrimeEquiv x p)) s).trans ?_
  erw [hs]
  let := IsLocalHom.of_surjective (stalkPrimeEquiv x p).toRingHom
    (stalkPrimeEquiv x p).surjective
  exact (ResidueField.map_residue (stalkPrimeEquiv x p).toRingHom
    (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p) a)).trans
      (congrArg (IsLocalRing.residue _) (stalkPrimeEquiv_specializes x p a))

theorem unitOfPrime_germSymbol (q : Branch x) (a : X.presheaf.stalk x)
    (ha : a ∉ q.prime.val.asIdeal) :
    q.unitOfPrime q.prime q.point_prime (q.germSymbol a ha) =
      Surface.germ q.prime a ha :=
  Additive.toMul.injective (Units.ext (unitOfPrime_symbol_val q _ q.point_prime a
    (fun _ => Units.mk0 (q.eval a) ((q.eval_ne_zero_iff a).mpr ha)) rfl))

variable (f : Y ⟶ X) [Etale f] {y : Y} (q : Branch y)

theorem eval_stalkMap (a : X.presheaf.stalk (f y)) :
    q.eval (f.stalkMap y a) = f.residueFieldMap q.val ((map f q).eval a) := by
  change IsLocalRing.residue _ (Y.presheaf.stalkSpecializes q.property.1 (f.stalkMap y a)) =
    ResidueField.map (f.stalkMap q.val).hom (IsLocalRing.residue _
      (X.presheaf.stalkSpecializes (q.property.1.map f.continuous) a))
  rw [ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue _)
    (f.stalkSpecializes_stalkMap_apply q.val y q.property.1 a).symm

theorem notMem_prime_stalkMap_iff (a : X.presheaf.stalk (f y)) :
    f.stalkMap y a ∉ q.prime.val.asIdeal ↔ a ∉ (map f q).prime.val.asIdeal := by
  rw [← eval_ne_zero_iff, ← eval_ne_zero_iff, eval_stalkMap]
  exact (map_ne_zero_iff (f.residueFieldMap q.val).hom
    (f.residueFieldMap q.val).hom.injective)

theorem pullUnit_germSymbol {p : Branch (f y)} (h : map f q = p)
    (a : X.presheaf.stalk (f y)) (ha : a ∉ p.prime.val.asIdeal)
    (hb : f.stalkMap y a ∉ q.prime.val.asIdeal) :
    pullUnit f q h (p.germSymbol a ha) = q.germSymbol (f.stalkMap y a) hb := by
  subst p
  rw [pullUnit_rfl, germSymbol, germSymbol]
  erw [map_symbol]
  exact congrArg symbol (funext fun _ => Units.ext (eval_stalkMap f q a).symm)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
