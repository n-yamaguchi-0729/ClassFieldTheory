/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ConstantDegree
public import Nyll.SchemeTheory.Descent.SmoothTwist

/-! # Specialization of a constant-field character to a rational point -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry SemilinearDescent

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E] [Algebra k E]
    {X Y : Scheme.{u}} [IsIntegral Y] [IsAffine Y]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

include ht hφ in
/-- A character with constant arithmetic Frobenius on a nonempty open
has the same value at every rational point over the chosen constant field. -/
theorem value_of_open_degree (q : Y ⟶ Spec (.of E)) [Smooth q] (j : Y ⟶ X)
    (hj : j ≫ p = q ≫ Spec.algebraMap k E)
    (U : Y.Opens) (hu : (U : Set Y).Nonempty)
    (t : T) (he : ∀ {F : Type u} [Field F] [Finite F] [Algebra E F]
      (v : Spec (.of F) ⟶ Y), v ≫ q = Spec.algebraMap E F → Set.range v ⊆ U →
        φ (fieldClass p (v ≫ j)) = Module.finrank E F • t)
    (x : Spec (.of E) ⟶ Y) (hx : x ≫ q = 𝟙 _) :
    φ (fieldClass p (x ≫ j)) = t := by
  let r := q ≫ Spec.algebraMap k E
  have := etale_constants k E
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsNoetherian Y := ⟨⟩
  have : Smooth r := by unfold r; infer_instance
  have : IsSeparated r := by unfold r; infer_instance
  have : LocallyOfFiniteType (j ≫ p) := hj.symm ▸ inferInstanceAs (LocallyOfFiniteType r)
  have := locallyOfFiniteType_of_comp j p
  obtain ⟨d, hc, hd⟩ := exists_constant_degree r q rfl
  let χ := (zmultiplesHom T t).comp d
  have hχ : Continuous χ := (continuous_of_discreteTopology (f := zmultiplesHom T t)).comp hc
  have hh : φ.comp (mapClasses r p j hj) = χ := by
    apply eq_of_open_fieldClass r _ _ hχ U hu _ ht (hφ.comp (continuous_mapClasses _ _ _ _))
    intro F _ _ v hv
    let : Algebra E F := (Spec.preimage (v ≫ q)).hom.toAlgebra
    have hq : v ≫ q = Spec.algebraMap E F := (Spec.map_preimage _).symm
    have := LocallyOfFiniteType.jacobsonSpace q
    have := ZeroCycle.isFinite_fieldPoint q v
    rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, he v hq hv]
    change _ = d (cycles r (ZeroCycle.fieldPoint v)) • t
    rw [hd, degree_fieldPoint q v hq, natCast_zsmul]
  have := LocallyOfFiniteType.jacobsonSpace q
  have := ZeroCycle.isFinite_fieldPoint q x
  rw [← mapClasses_fieldClass r p j hj, ← AddMonoidHom.comp_apply, hh]
  change d (cycles r (ZeroCycle.fieldPoint x)) • t = _
  rw [hd, ZeroCycle.degree_fieldPoint x q hx, one_smul]

end HigherDimensionalClassFieldTheory.Wiesend
