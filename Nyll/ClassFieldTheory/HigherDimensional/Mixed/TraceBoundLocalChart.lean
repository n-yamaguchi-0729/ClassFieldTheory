/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundLocalization
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceChartFactors

/-! # From a trace equation in a curve stalk to a completed trace chart

The same argument applies to horizontal and vertical curves. The generic
map localizes at the chosen equation and the integral map computes its
order. Commutativity of the completion square makes both evaluations
compatible with the algebra structure on the completed fibre. -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y C : Scheme.{u}} {U V : X.Opens} {p : Y ⟶ U.toScheme} [IsFiniteEtale p]
    {K L R : Type u} [Field K] [Field L] [Algebra K L] [CommRing R] [IsLocalRing R]
    {y : Spec (.of K) ⟶ U.toScheme} {g : C ⟶ X} {z : C}

local notation "S" => C.presheaf.stalk z
local notation "A" => X.presheaf.obj (Opposite.op V)
local notation "D" f => X.presheaf.obj (Opposite.op (X.basicOpen f))
local notation "B" f => traceSectionRing p f
local notation "q" f => CommRingCat.Hom.hom (Scheme.Hom.app (p ≫ U.ι) (X.basicOpen f))

/-- Transport a trace chart, including the integral witness and depth,
to the given completion of the generic field. -/
theorem exists_local_trace_chart (hs : TraceChartFactors p y L)
    (i : S →+* K) (j : S →+* R)
    (E : Type u) [Field E] [Algebra K E] [Algebra R E] [IsFractionRing R E]
    (hij : (algebraMap R E).comp j = (algebraMap K E).comp i)
    (hj : ∀ n a, j a ∈ maximalIdeal R ^ n ↔ a ∈ maximalIdeal S ^ n)
    (hgen : Spec.map (CommRingCat.ofHom i) ≫ C.fromSpecStalk z ≫ g = y ≫ U.ι)
    (hx : g z ∈ V) (f : Γ(X, V)) (hf : TraceChart p f)
    {N : ℕ} (ht : HasIntegralTrace p f N) {n : ℕ}
    (hn : traceGerm g z hx f ∉ maximalIdeal S ^ (n + 1)) :
    letI := (j.comp (traceGerm g z hx)).toAlgebra
    letI := (q f).toAlgebra
    letI := ((q f).comp (algebraMap A (D f))).toAlgebra
    ∃ (_ : Algebra (D f) E) (_ : Algebra A E),
      IsScalarTower A R E ∧ IsScalarTower A (D f) E ∧ IsScalarTower A (D f) (B f) ∧
      Module.Free (D f) (B f) ∧ Module.Finite (D f) (B f) ∧
      ∃ (ι : Type u) (_ : Fintype ι),
        Nonempty (E ⊗[D f] (B f) ≃ₐ[E] (ι → E ⊗[K] L)) ∧
          ∃ b : B f, IsIntegral A b ∧ Algebra.trace (D f) (B f) b = algebraMap A (D f) (f ^ N) ∧
            algebraMap A R f ∉ maximalIdeal R ^ (n + 1) := by
  let a := traceGerm g z hx
  let := (i.comp a).toAlgebra
  let := (j.comp a).toAlgebra
  let := (q f).toAlgebra
  let := ((q f).comp (algebraMap A (D f))).toAlgebra
  have hnot : j (a f) ∉ maximalIdeal R ^ (n + 1) := fun h => hn ((hj _ _).mp h)
  have hi : i (a f) ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun hij (a f)
    rw [RingHom.comp_apply, RingHom.comp_apply, h, map_zero] at he
    exact hnot (((IsFractionRing.injective R E) (he.trans (map_zero _).symm)).symm ▸
      Ideal.zero_mem _)
  obtain ⟨d, hD, he⟩ := exists_traceGerm_localization g z hx hf.affine f i hi
  let de := ((algebraMap K E).comp (algebraMap (D f) K)).toAlgebra
  let ae := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower (D f) K E := IsScalarTower.of_algebraMap_eq' rfl
  have hare : IsScalarTower A R E :=
    IsScalarTower.of_algebraMap_eq' (congrArg (fun r => RingHom.comp r a) hij.symm)
  have hade : IsScalarTower A (D f) E := IsScalarTower.of_algebraMap_eq' (by
    change (algebraMap K E).comp (algebraMap A K) = _
    rw [IsScalarTower.algebraMap_eq A (D f) K]
    rfl)
  obtain ⟨_, hfin, _⟩ := finiteEtale_sections_of_le p (hf.affine.basicOpen f) hf.le
  obtain ⟨ι, hι, e⟩ := hs.baseChange f hf (he.trans hgen) E
  obtain ⟨b, hb, ht⟩ := ht
  exact ⟨de, ae, hare, hade, IsScalarTower.of_algebraMap_eq' rfl, hf.free,
    RingHom.finite_algebraMap.mp hfin, ι, hι, e, b, hb, ht, hnot⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
