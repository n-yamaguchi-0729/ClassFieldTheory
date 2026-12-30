/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormCycles
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OpenCurve

/-! # The arithmetic reciprocity square for finite extensions -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

local notation "U" => places K (Set.range j)
local notation "V" => places L (Set.range i)
local notation "C" => Classes K U
local notation "B" => Classes L V

variable {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Θ" => TopologicalAbelianization π₁ᵉᵗ(y)

/-- Compatibility at arbitrary geometric points, including ramified and
non-Galois extensions and further deletion of primes on the source. -/
theorem curveReciprocity_push (b : B) :
    abelianFundamentalGroupHom y f z (curveReciprocity L i y b) =
      curveReciprocity K j z (push K L j i f hf b) := by
  have := jacobson_open K j
  have := locallyOfFiniteType_map K L j i f hf
  let φ := (abelianFundamentalGroupHom y f z).comp (curveReciprocity L i y)
  let ψ := (curveReciprocity K j z).comp (push K L j i f hf)
  have : T2Space (Additive Π) := inferInstanceAs (T2Space Π)
  have he : φ.toMonoidHom.toAdditive = ψ.toMonoidHom.toAdditive := by
    apply continuous_hom_ext L i φ.continuous ψ.continuous
    intro x
    have := finite_residueField L i x
    have := finite_residueField K j (f.onClosedPoints x)
    apply congrArg Additive.ofMul
    change abelianFundamentalGroupHom y f z
      (curveReciprocity L i y (cycles L i (ZeroCycle.point x)).toMul) =
      curveReciprocity K j z (push K L j i f hf (cycles L i (ZeroCycle.point x)).toMul)
    rw [curveReciprocity_point, closedPointFrobenius_map, push_cycles, ZeroCycle.push_point,
      map_nsmul, toMul_nsmul, map_pow, curveReciprocity_point]
  exact congrArg (Additive.toMul : Additive Π → Π) (DFunLike.congr_fun he (Additive.ofMul b))

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
