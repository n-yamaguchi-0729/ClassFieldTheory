/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusInvariantBound
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FibreArithmeticMonodromy

/-! # Bounds for characters trivial on a marked section -/

public section

universe u v

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
    {T : Scheme.{u}} {A : Type v} [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- Restricting any arithmetic character gives a Galois-invariant character
on the geometric abelianization, even with a separately specified base point. -/
theorem invariant_restriction_of_arithmetic_character
    [CompactSpace T] [QuasiSeparatedSpace T] (q : T ⟶ Spec (.of k))
    [ConnectedSpace ↥(Limits.pullback (ξ k L) q)]
    (y : GeometricPoint (Limits.pullback (ξ k L) q)) (z : y.source ⟶ T)
    (hz : y.hom ≫ Limits.pullback.snd (ξ k L) q = z) (χ : π₁ᵉᵗ(z) →ₜ* A)
    (σ : Gal(L/k)) :
    let j := pointedFundamentalGroupHom (Limits.pullback.snd (ξ k L) q) y.hom z hz
    let ψ := TopologicalAbelianization.lift (χ.comp j)
    ∀ a, ψ (geometricAbelianGaloisAction k L T q y.hom σ a) = ψ a := by
  subst z
  intro j ψ a
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  obtain ⟨g, x', _, h, he⟩ := exists_geometricAbelianGaloisAction_lift L q y.hom σ x
  rw [he]
  let i := fundamentalGroupHom (Limits.pullback.snd (ξ k L) q) y.hom
  change i x' = g * i x * g⁻¹ at h
  change χ (i x') = χ (i x)
  rw [h, map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]

/-- A bound on invariant geometric characters gives the same bound on the
arithmetic characters trivial on the section. -/
theorem BoundsFibreFrobenius.arithmetic
    {X S : Scheme.{u}} [IsIntegral S] {f : X ⟶ S} {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    {b : Spec (.of Λ) ⟶ S} {Q : Type*} [Group Q] [TopologicalSpace Q]
    {δ : π₁ᵉᵗ(b) →ₜ* Q} {c : Q} {ℓ d : ℕ} (h : BoundsFibreFrobenius A f b δ c ℓ d)
    [Finite k] (w : Spec (.of k) ⟶ S) (γ : π₁ᵉᵗ(b))
    (hγ : IsFieldFrobenius b w γ) (hc : IsConj c (δ γ))
    (q : T ⟶ Spec (.of k)) [IsProper q] [GeometricallyConnected q]
    (i : T ⟶ X) (hi : IsPullback i q f w)
    (r : Spec (.of k) ⟶ T) (hr : r ≫ q = 𝟙 _) [IsAlgClosed L]
    (χ : π₁ᵉᵗ(ξ k L ≫ r) →ₜ* A) (hχ : χ.comp (fundamentalGroupHom r (ξ k L)) = 1)
    (m : ℕ) (hm : ∀ a, χ a ^ ℓ ^ m = 1) (g : π₁ᵉᵗ(ξ k L ≫ r)) : χ g ^ ℓ ^ d = 1 := by
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated q
  have : ConnectedSpace ↥(Limits.pullback (ξ k L) q) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ k L) q)
  let := Fintype.ofFinite k
  let z := ξ k L ≫ r
  have hz : z ≫ q = ξ k L := by
    rw [show z = ξ k L ≫ r from rfl, Category.assoc, hr, Category.comp_id]
  let y : GeometricPoint (Limits.pullback (ξ k L) q) :=
    { residueField := L
      hom := Limits.pullback.lift (𝟙 _) z ((Category.id_comp _).trans hz.symm) }
  let u := Limits.pullback.snd (ξ k L) q
  have hy : y.hom ≫ u = z := Limits.pullback.lift_snd _ _ _
  let j := pointedFundamentalGroupHom u y.hom z hy
  let ψ := TopologicalAbelianization.lift (χ.comp j)
  have hψ (a) : ψ a ^ ℓ ^ m = 1 := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
    exact hm (j x)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hbound := h k w γ hγ hc T q i hi L y ψ
    (invariant_restriction_of_arithmetic_character q y z hy χ σ) m hψ
  let F := pointedFundamentalGroupHom q z (ξ k L) hz
  let s := fundamentalGroupHom r (ξ k L)
  have hs : Function.RightInverse s F := pointedFundamentalGroupHom_rightInverse q r hr _
  have hk := pointed_ker_eq_range_of_ker_eq_range u q y.hom z (ξ k L) hy hz
    (fundamentalGroupHom_constantField_ker_eq_range k L q y.hom)
  have ht : g / s (F g) ∈ F.toMonoidHom.ker := by
    change F (g / s (F g)) = 1
    rw [map_div, hs (F g), div_self']
  rw [show F.toMonoidHom.ker = j.toMonoidHom.range from hk] at ht
  obtain ⟨a, ha⟩ := ht
  have hb : χ (j a) ^ ℓ ^ d = 1 := hbound (TopologicalAbelianization.mk _ a)
  change j a = g / s (F g) at ha
  rwa [ha, map_div, show χ (s (F g)) = 1 from DFunLike.congr_fun hχ (F g), div_one] at hb

end AlgebraicGeometry.FiniteEtale
