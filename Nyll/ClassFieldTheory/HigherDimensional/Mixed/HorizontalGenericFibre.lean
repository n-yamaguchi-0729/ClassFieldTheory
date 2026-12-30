/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModelMap

/-! # The generic fibre square for a morphism of horizontal curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {T V : Scheme.{u}} [IsIntegral T] [IsIntegral V]
    (j : T ⟶ Spec (.of (𝓞 K))) (i : V ⟶ Spec (.of (𝓞 L)))
    [IsOpenImmersion j] [IsOpenImmersion i] (f : V ⟶ T)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

include hf in
/-- Taking generic points recovers the original embedding of number fields. -/
theorem horizontal_genericSource_comp :
    Arithmetic.genericSource L i ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Arithmetic.genericSource K j := by
  apply (cancel_mono j).mp
  rw [Category.assoc, hf, ← Category.assoc, Arithmetic.genericSource_comp,
    Category.assoc, Arithmetic.genericSource_comp, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext rfl)

/-- The upper generic point is a subobject of the generic fibre. -/
theorem mono_horizontal_genericSource_lift :
    Mono (pullback.lift _ _ (horizontal_genericSource_comp K L j i f hf)) := by
  have : Mono (pullback.lift _ _ (horizontal_genericSource_comp K L j i f hf) ≫
      pullback.fst f (Arithmetic.genericSource K j)) := by
    rw [pullback.lift_fst]
    infer_instance
  exact mono_of_mono _ (pullback.fst f (Arithmetic.genericSource K j))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
