/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.FreeExtension
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
public import StacksFrontier.RingTheory.RegularRing.FaithfullyFlatDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat

/-! # Regular quotients with a prescribed Frobenius orbit -/

@[expose] public section

noncomputable section

universe u

namespace MulSemiringAction

theorem HasUnitDifferences.regular {G S : Type*} [Group G] [Finite G] [CommRing S] [IsDomain S]
    [IsRegularRing S] [MulSemiringAction G S] (h : HasUnitDifferences G S) :
    IsRegularRing (FixedPoints.subring S G) := by
  let A := FixedPoints.subring S G
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr Subtype.val_injective
  have : Algebra.IsInvariant A S G := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral A S G
  have := h.etale
  exact IsRegularRing.of_faithfullyFlat S

variable {E L : Type u} [Field E] [Field L] [Finite L] [Algebra E L]
    {S : Type u} [CommRing S] [MulSemiringAction Gal(L/E) S]

/-- An equivariant point restricts to a rational point of the quotient. -/
theorem exists_invariant_point (b : S →+* L) (hb : ∀ (g : Gal(L/E)) s, b (g • s) = g (b s)) :
    ∃ c : FixedPoints.subring S Gal(L/E) →+* E, (algebraMap E L).comp c =
      b.comp (FixedPoints.subring S Gal(L/E)).subtype := by
  let A := FixedPoints.subring S Gal(L/E)
  let x := b.comp A.subtype
  have h (s : A) : x s ∈ Set.range (algebraMap E L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    change g (b s.val) = b s.val
    rw [← hb, s.property g]
  choose y hy using h
  have hi := (algebraMap E L).injective
  let c : A →+* E :=
    { toFun := y
      map_zero' := hi (by rw [hy, map_zero, map_zero])
      map_one' := hi (by rw [hy, map_one, map_one])
      map_add' := fun a b ↦ hi (by rw [hy, map_add, map_add, hy, hy])
      map_mul' := fun a b ↦ hi (by rw [hy, map_mul, map_mul, hy, hy]) }
  exact ⟨c, RingHom.ext hy⟩

/-- Choose a primitive element to separate the translates of a point.
No divisibility condition on the degree of the field extension is needed. -/
theorem exists_free_frobenius_extension [IsDomain S] (x : S →+* E)
    (hx : ∀ (g : Gal(L/E)) r, x (g • r) = x r) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : MulSemiringAction Gal(L/E) B)
      (i : S →+* B) (b : B →+* L),
      i.Smooth ∧ Function.Injective i ∧ HasUnitDifferences Gal(L/E) B ∧
      b.comp i = (algebraMap E L).comp x ∧
      (∀ (g : Gal(L/E)) r, i (g • r) = g • i r) ∧ ∀ (g : Gal(L/E)) s, b (g • s) = g (b s) := by
  obtain ⟨l, hl⟩ := Field.exists_primitive_element E L
  apply exists_free_extension (G := Gal(L/E)) ((algebraMap E L).comp x) _ l
  · intro g h he
    have e : g.toAlgHom = h.toAlgHom := by
      apply AlgHom.ext_of_fieldAdjoin_eq_top hl
      rintro a (rfl : a = l)
      exact he
    exact AlgEquiv.ext fun a ↦ DFunLike.congr_fun e a
  · intro g r
    change algebraMap E L (x (g • r)) = g (algebraMap E L (x r))
    rw [hx, AlgEquiv.commutes]

end MulSemiringAction
