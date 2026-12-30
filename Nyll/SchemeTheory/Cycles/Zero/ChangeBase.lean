/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverField
public import Nyll.SchemeTheory.Cycles.Zero.OverIntegers
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceSituation

/-! # Independence of the base for zero-cycles over Jacobson schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry

namespace ZeroCycle

variable {X : Scheme.{u}} (C D : ChowSituation.{u}) [JacobsonSpace C.S] [JacobsonSpace D.S]
    (hC : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (hD : ∀ s : D.S, IsClosed ({s} : Set D.S) → D.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p] (q : X ⟶ D.S) [LocallyOfFiniteType q]

include hC hD in
/-- The dimension of a point is intrinsic, as it is the dimension
of its reduced closure, for either base. -/
theorem relativeDimension_eq :
    relativeDimension C.dimensionFunction p = relativeDimension D.dimensionFunction q := by
  funext x
  let V := integralComponentAt x
  have : IsIntegral V.subscheme := isIntegral_integralComponentAt x
  have hgen : IsGenericPoint (genericPoint V.subscheme) (Set.univ : Set V.subscheme) :=
    (IrreducibleSpace.isIrreducible_univ _).isGenericPoint_genericPoint isClosed_univ
  have h := (topologicalKrullDim_eq_relativeDimension_toNat C hC p V.subschemeι _
    hgen).symm.trans (topologicalKrullDim_eq_relativeDimension_toNat D hD q V.subschemeι _ hgen)
  have he : V.subschemeι (genericPoint V.subscheme) = x := genericPointOf_integralComponentAt x
  rw [he] at h
  have hn : (relativeDimension C.dimensionFunction p x).toNat =
      (relativeDimension D.dimensionFunction q x).toNat := by exact_mod_cast h
  have := relativeDimension_nonneg C hC p x
  have := relativeDimension_nonneg D hD q x
  omega

theorem toChow_ker_eq [CompactSpace X] :
    (toChow C hC p).ker = (toChow D hD q).ker := by
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, toChow_eq_zero_iff, toChow_eq_zero_iff]
  exact isRationallyEquivalentToZero_congr C D p q
    (fun _ j _ => relativeDimension_eq C D hC hD (j ≫ p) (j ≫ q)) 0 _ _ rfl

end ZeroCycle

namespace IntegerChowZero

attribute [local instance] jacobsonSpace_spec_uliftInt

variable {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c]

theorem ker_eq_field : (classOf p).ker = (ChowZero.classOf c).ker := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  exact ZeroCycle.toChow_ker_eq integerChowSituation (fieldChowSituation k)
    integer_dimension_zero (fun _ _ => rfl) p c

/-- The integral and field Chow groups are canonically identical for
a vertical scheme, whether or not it is reduced, proper or regular. -/
def fieldEquiv : IntegerChowZero p ≃+ ChowZero c :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (classOf_surjective p)).symm.trans
    (QuotientAddGroup.liftEquiv _ (ChowZero.classOf_surjective c) (ker_eq_field p c))

@[simp]
theorem fieldEquiv_classOf (d : ZeroCycle X) :
    fieldEquiv p c (classOf p d) = ChowZero.classOf c d := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (classOf_surjective p)
  change fieldEquiv p c (e (QuotientAddGroup.mk d)) = _
  rw [fieldEquiv, AddEquiv.trans_apply, show
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (classOf_surjective p)).symm
      (e (QuotientAddGroup.mk d)) = QuotientAddGroup.mk d from e.symm_apply_apply _]
  rfl

@[simp]
theorem fieldEquiv_symm_classOf (d : ZeroCycle X) :
    (fieldEquiv p c).symm (ChowZero.classOf c d) = classOf p d :=
  (fieldEquiv p c).symm_apply_eq.mpr (fieldEquiv_classOf p c d).symm

theorem fieldEquiv_push {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q]
    (d : Y ⟶ Spec (.of k)) [LocallyOfFiniteType d] [QuasiCompact d]
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p) (e : f ≫ d = c) (a : IntegerChowZero p) :
    fieldEquiv q d (push p q f h a) = ChowZero.push c d f e (fieldEquiv p c a) := by
  obtain ⟨z, rfl⟩ := classOf_surjective p a
  rw [push_classOf, fieldEquiv_classOf, fieldEquiv_classOf, ChowZero.push_classOf]

end IntegerChowZero

end AlgebraicGeometry
