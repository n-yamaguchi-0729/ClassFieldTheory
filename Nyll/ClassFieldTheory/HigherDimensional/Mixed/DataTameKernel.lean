/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPrimaryAssembly
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameFiniteness

/-! # The characteristic component is the only exceptional prime -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

local notation "Ab" => TopologicalAbelianization.mk
local notation "mkₐ" => TopologicalAbelianization.mkₜ

variable [IsIntegral X] {k : Type u} [Field k] [Finite k]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]
    (z : Spec (.of Ω) ⟶ X)

/-- An abelian realization of exponent prime to the characteristic
factors through the tame abelian fundamental group. -/
theorem ker_toTame_le_of_coprime {N : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (ha : IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup))
    {n : ℕ} (hn : n.Coprime (ringChar k)) (he : ∀ g : π₁ᵉᵗ(z), g ^ n ∈ N) :
    ((toTame c z).comp (mkₐ _)).toMonoidHom.ker ≤ N.toSubgroup := by
  let Q := π₁ᵉᵗ(z) ⧸ N.toSubgroup
  let : CommGroup Q := { mul_comm := ha.is_comm.comm }
  let φ := TopologicalAbelianization.lift (quotientProj N)
  have hpow (x : TopologicalAbelianization π₁ᵉᵗ(z)) : φ x ^ n = 1 := by
    obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk _ x
    rw [← map_pow, ← map_pow]
    exact quotientProj_eq_one_iff.mpr (he _)
  let H := φ.toMonoidHom.ker.toAddSubgroup
  have ho : IsOpen (H : Set (Additive (TopologicalAbelianization π₁ᵉᵗ(z)))) :=
    (isOpen_discrete ({1} : Set Q)).preimage φ.continuous
  have hw : wildMonodromy c z ≤ H := by
    rw [wildMonodromy_eq]
    apply AddSubgroup.topologicalClosure_minimal _ _ (isClosed_singleton.preimage φ.continuous)
    apply AddSubgroup.map_le_iff_le_comap.mpr
    apply (wildSubgroup_le_iff c _).mpr
    intro C
    apply (curveWild_le_iff _ _
      ((ho.preimage (Wiesend.continuous_reciprocity c z)).preimage
        (Wiesend.continuous_fromCurve c C))).mpr
    intro a _
    refine ⟨n, hn, ?_⟩
    change φ (Wiesend.reciprocity c z (Wiesend.fromCurve c C (n • a))).toMul = 1
    rw [map_nsmul, map_nsmul, toMul_nsmul, map_pow, hpow]
  intro a he
  exact quotientProj_eq_one_iff.mp (show φ (Ab _ a) = 1 from
    hw ((toTame_eq_one_iff c z _).mp he))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
