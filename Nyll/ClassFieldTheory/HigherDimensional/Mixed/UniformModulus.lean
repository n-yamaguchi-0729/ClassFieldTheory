/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusReciprocity

/-! # A single ideal for separately continuous cycle maps

A map out of zero cycles can have a different conductor on each curve.
Over a regular arithmetic scheme with totally imaginary constants, a
single ideal on the compactification suffices, simultaneously on all
curves. This also identifies the kernel filtration used in comparison
with any other cycle presentation.
-/

@[expose] public section

noncomputable section

universe u v w w'

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {J : Type w} [Preorder J] {S : InverseSystem.{w, w'} (I := J)}
    [∀ i, AddCommGroup (S.X i)]

section

variable {T : Scheme.{u}} {r : T ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]

theorem CycleFamily.Cofinal.exists_ker_le {s : CycleFamily r S} (hs : s.Cofinal)
    {A : Type*} [AddCommGroup A] (f : ZeroCycle T →+ A)
    (hf : RespectsCurveRelations r f) : ∃ i, (s.map i).ker ≤ f.ker := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨g, hg, -⟩ := (respectsCurveRelations_iff_wiesend r f).mp hf
  let V : OpenAddSubgroup (Classes r) :=
    ⟨g.toAddMonoidHom.ker, (isOpen_discrete ({0} : Set A)).preimage g.continuous⟩
  obtain ⟨i, hi⟩ := hs V
  refine ⟨i, fun a ha => ?_⟩
  rw [AddMonoidHom.mem_ker, ← hg]
  exact hi ha

end

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsIntegral U.toScheme] [IsDominant p]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField) (hU : IsRegular U.toScheme)

include e hU in
theorem respectsCurveRelations_iff_modulus {A : Type*} [AddCommGroup A]
    (f : ZeroCycle U.toScheme →+ A) :
    RespectsCurveRelations p f ↔ ∃ I, modulusRelations q p I ≤ f.ker := by
  constructor
  · intro hf
    obtain ⟨i, hi⟩ := (modulusFamily_cofinal q p e hU).exists_ker_le f hf
    exact ⟨OrderDual.ofDual i, (modulusFamily_ker q p i) ▸ hi⟩
  · rintro ⟨I, hi⟩
    exact (respectsCurveRelations_iff p f).mpr ⟨modulusConditions q p I, hi⟩

include e hU in
theorem cofinal_iff_modulus (s : CycleFamily p S) :
    s.Cofinal ↔ ∀ I, ∃ i, (s.map i).ker ≤ modulusRelations q p I := by
  constructor
  · intro hs I
    obtain ⟨i, hi⟩ := hs.exists_ker_le _
      ((modulusFamily q p).respects (OrderDual.toDual I))
    rw [modulusFamily_ker] at hi
    exact ⟨i, hi⟩
  · intro h V
    obtain ⟨j, hj⟩ := modulusFamily_cofinal q p e hU V
    rw [modulusFamily_ker] at hj
    obtain ⟨i, hi⟩ := h (OrderDual.ofDual j)
    exact ⟨i, hi.trans hj⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
