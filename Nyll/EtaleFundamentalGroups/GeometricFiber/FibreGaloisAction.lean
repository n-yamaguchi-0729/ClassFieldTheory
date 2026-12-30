/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteFibreMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FibreArithmeticMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFibreTrivialization
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup.FiberComparison

/-! # Comparison of fibre Galois actions through the same finite quotient

For any arithmetic fibre, the Galois action on geometric abelianization
modulo `n` is the restriction of the common finite action on the base.
Over a finite field this identifies the actual arithmetic Frobenius
action from its image in the finite quotient.
-/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace S]
    {Λ : Type u} [Field Λ] [IsSepClosed Λ]

omit [ConnectedSpace S] [IsSepClosed Λ] in
private theorem change_action_path {Ω : Type u} [Field Ω]
    {G A B : Type*} [Group G] [TopologicalSpace G] [Group A] [Group B]
    {b : Spec (.of Λ) ⟶ S} {x : Spec (.of Ω) ⟶ S}
    (r t : fiber x ≅ fiber b) (ρ : π₁ᵉᵗ(b) →* MulAut A)
    (φ : G →ₜ* π₁ᵉᵗ(x)) (F : G → MulAut B) (e : B ≃* A)
    (he : ∀ σ a, e (F σ a) = ρ (r.conjAut (φ σ)) (e a)) :
    ∃ d : B ≃* A, ∀ σ a, d (F σ a) = ρ (t.conjAut (φ σ)) (d a) := by
  let c := Aut.of (r.symm ≪≫ t)
  have hc (g : π₁ᵉᵗ(x)) : t.conjAut g * c = c * r.conjAut g := by
    have h : t.conjAut g = c * r.conjAut g * c⁻¹ :=
      fundamentalGroupIsoOfFiberIso_eq_conj x b r t g
    rw [h, inv_mul_cancel_right]
  refine ⟨e.trans (ρ c), fun σ a ↦ ?_⟩
  change ρ c (e (F σ a)) = ρ (t.conjAut (φ σ)) (ρ c (e a))
  rw [he, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, hc]

private theorem action_of_arithmetic_lifts
    {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    (q : T ⟶ Spec (.of k)) [CompactSpace T] [QuasiSeparatedSpace T]
    [ConnectedSpace ↥(Limits.pullback (ξ k L) q)]
    (y : GeometricPoint (Limits.pullback (ξ k L) q))
    {G H A : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group A]
    (n : ℕ) (e : abelianModPower π₁ᵉᵗ(y.hom) n ≃* A)
    (p : G →ₜ* H) (ρ : H →* MulAut A)
    (d : π₁ᵉᵗ(y.hom ≫ Limits.pullback.snd (ξ k L) q) →ₜ* G)
    (r : Gal(L/k) → H)
    (hr : ∀ g, p (d g) =
      r (arithmeticFundamentalGroupHom k L q (y.hom ≫ Limits.pullback.snd (ξ k L) q) g))
    (he : let u := fundamentalGroupHom (Limits.pullback.snd (ξ k L) q) y.hom
      ∀ (g : G) (x x' : π₁ᵉᵗ(y.hom)), d (u x') = g * d (u x) * g⁻¹ →
        e (abelianModPowerMk _ n x') = ρ (p g) (e (abelianModPowerMk _ n x))) :
    ∀ σ x, e (powerQuotientAction n (geometricAbelianGaloisAction k L T q y.hom σ) x) =
      ρ (r σ) (e x) := by
  intro σ x
  obtain ⟨x, rfl⟩ := abelianModPowerMk_surjective (G := π₁ᵉᵗ(y.hom)) n x
  obtain ⟨g, x', hg, hx, hσ⟩ := exists_geometricAbelianGaloisAction_lift L q y.hom σ x
  have hfrob : p (d g) = r σ := (hr g).trans (congrArg r hg)
  change e (powerQuotientAction n (geometricAbelianGaloisAction k L T q y.hom σ)
    (QuotientGroup.mk' _ (TopologicalAbelianization.mk _ x))) = _
  rw [powerQuotientAction_mk, hσ, ← hfrob]
  apply he (d g) x x'
  rw [hx, map_mul, map_mul, map_inv]

omit [ConnectedSpace X] [ConnectedSpace S] [IsSepClosed Λ] in
private theorem exists_equiv_of_geometric_conjugation
    {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    [IsAlgClosed L] (f : X ⟶ S) (w : Spec (.of k) ⟶ S)
    (q : T ⟶ Spec (.of k)) [CompactSpace T] [QuasiSeparatedSpace T]
    [ConnectedSpace ↥(Limits.pullback (ξ k L) q)]
    (i : T ⟶ X) (hi : i ≫ f = q ≫ w)
    (y : GeometricPoint (Limits.pullback (ξ k L) q))
    (z : Spec (.of Λ) ⟶ X) (b : Spec (.of Λ) ⟶ S) (hz : z ≫ f = b)
    (t : fiber ((y.hom ≫ Limits.pullback.snd (ξ k L) q) ≫ i) ≅ fiber z)
    (r₀ : fiber (ξ k L ≫ w) ≅ fiber b)
    {A : Type*} [Group A] (n : ℕ) (ρ : π₁ᵉᵗ(b) →* MulAut A)
    (e : abelianModPower π₁ᵉᵗ(y.hom) n ≃* A)
    (he : let j := Limits.pullback.snd (ξ k L) q
      let a := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
        (pointedFundamentalGroupHom (j ≫ i) y.hom ((y.hom ≫ j) ≫ i) (Category.assoc _ _ _).symm)
      ∀ (g : π₁ᵉᵗ(z)) (x x' : π₁ᵉᵗ(y.hom)), a x' = g * a x * g⁻¹ →
        e (abelianModPowerMk _ n x') =
          ρ (pointedFundamentalGroupHom f z b hz g) (e (abelianModPowerMk _ n x))) :
    let F := geometricAbelianGaloisAction k L T q y.hom
    ∃ d : abelianModPower π₁ᵉᵗ(y.hom) n ≃* A,
      ∀ (σ : Gal(L/k)) (x : abelianModPower π₁ᵉᵗ(y.hom) n),
        d (powerQuotientAction n (F σ) x) =
          ρ (r₀.conjAut (fieldSourceAbsoluteGaloisHom k L w σ)) (d x) := by
  intro F
  let j := Limits.pullback.snd (ξ k L) q
  let a := y.hom ≫ j
  let p := pointedFundamentalGroupHom f z b hz
  obtain ⟨r, hr⟩ := exists_base_path_of_arithmetic_square L f w q i hi a z b hz t
  let d := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
    (fundamentalGroupHom i a)
  let u := fundamentalGroupHom j y.hom
  have hc : (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (pointedFundamentalGroupHom (j ≫ i) y.hom (a ≫ i) (Category.assoc _ _ _).symm) =
      d.comp u := by
    rw [← pointedFundamentalGroupHom_comp j i y.hom a (a ≫ i) rfl rfl]
    rfl
  refine change_action_path r r₀ ρ (fieldSourceAbsoluteGaloisHom k L w)
    (fun σ ↦ powerQuotientAction n (F σ)) e ?_
  refine action_of_arithmetic_lifts L q y n e p ρ d
    (fun σ ↦ r.conjAut (fieldSourceAbsoluteGaloisHom k L w σ)) hr ?_
  intro _ g x x' hx
  apply he g x x'
  rw [hc]
  exact hx

/-- One fixed finite base quotient computes the bounded geometric Galois
action in every arithmetic fibre, for any prescribed path on the base. -/
theorem exists_abelianModPower_equiv_of_arithmetic_fibre
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) (b : Spec (.of Λ) ⟶ S)
    (V : FiniteEtale X) [IsGalois V] (v : (fiber (b ≫ s)).obj V)
    (n : ℕ) (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n)
    {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    [IsAlgClosed L] (w : Spec (.of k) ⟶ S)
    (q : T ⟶ Spec (.of k)) [IsProper q] [GeometricallyConnected q]
    (i : T ⟶ X) (hi : IsPullback i q f w)
    (y : GeometricPoint (Limits.pullback (ξ k L) q))
    (r₀ : fiber (ξ k L ≫ w) ≅ fiber b) :
    let := QuasiCompact.compactSpace_of_compactSpace q
    let := quasiSeparatedSpace_of_quasiSeparated q
    let := GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ k L) q)
    let p := pointedFundamentalGroupHom f (b ≫ s) b (by rw [Category.assoc, hs, Category.comp_id])
    let U := galoisPointStabilizer V (b ≫ s) v
    let δ := relativeBaseQuotient p U (fundamentalGroupHom s b)
    let ρ := quotientConjugationAbelianModPower (relativeKernelImage p U) n
    let F := geometricAbelianGaloisAction k L T q y.hom
    ∃ e : abelianModPower π₁ᵉᵗ(y.hom) n ≃* abelianModPower (relativeKernelImage p U) n,
      ∀ (σ : Gal(L/k)) (a : abelianModPower π₁ᵉᵗ(y.hom) n),
        e (powerQuotientAction n (F σ) a) =
          ρ (δ (r₀.conjAut (fieldSourceAbsoluteGaloisHom k L w σ))) (e a) := by
  intro _ _ _ p U δ ρ F
  let j := Limits.pullback.snd (ξ k L) q
  let a := y.hom ≫ j
  let z := b ≫ s
  have hz : z ≫ f = b := by rw [show z = b ≫ s from rfl, Category.assoc, hs, Category.comp_id]
  let t := (nonempty_fiber_iso (a ≫ i) z).some
  let c := algebraicClosureGeometricPoint k L
  have hj : IsPullback (j ≫ i) (Limits.pullback.fst (ξ k L) q) f (ξ k L ≫ w) :=
    (IsPullback.of_hasPullback (ξ k L) q).flip.paste_horiz hi
  have hgeom := TrivializesAbelianQuotients.of_isPullback f V (c.map w) _ _ hj (h (c.map w))
  obtain ⟨e, he⟩ := exists_abelianModPower_equiv_of_fibre f s hs b V v (ξ k L ≫ w)
    _ _ hj n hgeom y (a ≫ i) (Category.assoc _ _ _).symm t
  exact exists_equiv_of_geometric_conjugation L f w q i hi.w y z b hz t r₀ n
    (ρ.comp δ.toMonoidHom) e he

end AlgebraicGeometry.FiniteEtale
