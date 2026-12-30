/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataTameKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricInduction

/-! # Assembly of geometric abelian covering data -/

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


include c in
/-- Away from the characteristic no tameness assumption is needed. -/
theorem AbelianDatum.realizable_primary_geometric [Smooth c] (h : AbelianDatum p D)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (he : ℓ ≠ ringChar k) (hp : D.IsPrimary ℓ) :
    D.Realizable := by
  have hu : IsUnit (ℓ : k) := by
    rw [isUnit_iff_ne_zero, Ne, ringChar.spec]
    intro hd
    exact he (((Nat.dvd_prime hℓ).mp hd).resolve_left (CharP.prime_ringChar k).ne_one).symm
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have H : AbelianDatum (c ≫ 𝟙 _ ≫ t) D := by
    simpa only [SplittingRule.pull_id] using h.pull (c ≫ 𝟙 _ ≫ t) (𝟙 X)
  exact H.realizable_over_smooth_base t (𝟙 _) (.inl inferInstance) hℓ c hp (.inl hu)

/-- The image of one closed point is open in the tame abelian group.
Thus the wild characteristic needs just one additional open subgroup. -/
theorem AbelianDatum.realizable_of_characteristic [Smooth c] (h : AbelianDatum p D)
    (he : (D.primary (ringChar k)).Realizable) : D.Realizable := by
  have := isNormal_of_isRegular X (isRegular_of_smooth_over_field c)
  let z := X.algClosedPointHom (Classical.arbitrary X)
  have hd := dense_fieldFrobeniusElements_normal p z
  obtain ⟨_, E, _, _, x, -⟩ := hd.nonempty
  have := isFinite_fieldPoint p x
  have : IsFinite (x ≫ c) := ZeroCycle.isFinite_fieldPoint (𝟙 _) _
  let y := ξ₀ E
  have ho : IsOpen (Set.range ((toTame c z).comp (abelianFundamentalGroupHom y x z))) := by
    let τ := tameAbelianMap (x ≫ c) c x y z rfl
    have hτ : IsOpen (Set.range τ) := isOpen_range_tameAbelianMap c z (x ≫ c) x rfl y
    change IsOpen (Set.range (τ ∘ toTame (x ≫ c) y))
    rw [(surjective_toTame _ _).range_comp τ]
    exact hτ
  obtain ⟨U, hu⟩ := he _ z
  apply primary_assembly h.points z y x
    (dense_fieldFrobeniusElements_smooth (𝟙 (Spec (.of E))) y)
    (SplittingRule.HasPoints.fits h.points x) (toTame c z) ho U
  intro ℓ hℓ
  by_cases hchar : ℓ = ringChar k
  · subst ℓ
    exact ⟨U, hu, .inl le_rfl⟩
  have hp : (D.primary ℓ).IsPrimary ℓ := SplittingRule.HasPoints.isPrimary h.points hℓ
  have ha := h.primary hℓ
  obtain ⟨N, hn⟩ := ha.realizable_primary_geometric c hℓ hchar hp _ z
  obtain ⟨d, hd⟩ := SplittingRule.Fits.primary_exponent hn hd hp hℓ
  exact ⟨N, hn, .inr (ker_toTame_le_of_coprime c z (ha.abelian_realization hn)
    (((Nat.coprime_primes hℓ (CharP.prime_ringChar k)).mpr hchar).pow_left d) hd)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
