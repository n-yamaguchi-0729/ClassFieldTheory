/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFibreImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticAlgebraicClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-! # Arithmetic specialization and its action on geometric power quotients

Compare two arithmetic fibres of a proper smooth family. If the first
field surjects onto the group of the base and the second fibre injects
into the total group, a kernel test at exponent `ℓ` and torsion-freeness
on the second fibre give a comparison for every power of `ℓ`. The action
of a prescribed Galois element of the second field comes from a single
element of the first arithmetic group, independent of the power.
-/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T Z : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace X]
    {K M k L : Type u} [Field K] [Field M] [Algebra K M] [IsAlgClosure K M] [IsAlgClosed M]
    [Field k] [Field L] [Algebra k L] [IsSepClosure k L] [IsSepClosed L]

/-- Comparison of geometric fundamental groups modulo all powers, with
a simultaneous lift of an arithmetic Galois action. -/
theorem exists_arithmetic_power_comparison
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (w : Spec (.of K) ⟶ S) (q : T ⟶ Spec (.of K)) [GeometricallyConnected q] [IsProper q]
    (i : T ⟶ X) (hi : IsPullback i q f w)
    (v : Spec (.of k) ⟶ S) (p : Z ⟶ Spec (.of k)) [GeometricallyConnected p] [IsProper p]
    (j : Z ⟶ X) (hj : IsPullback j p f v)
    (y : GeometricPoint (Limits.pullback (ξ K M) q))
    (z : GeometricPoint (Limits.pullback (ξ k L) p))
    (hw : Function.Surjective
      (fundamentalGroupHom w ((y.hom ≫ Limits.pullback.snd (ξ K M) q) ≫ q)))
    (hinj : Function.Injective
      (fundamentalGroupHom j (z.hom ≫ Limits.pullback.snd (ξ k L) p)))
    (ℓ : ℕ)
    (hker : let h := Limits.pullback.snd (ξ K M) q
      ∀ x, fundamentalGroupHom i (y.hom ≫ h) (fundamentalGroupHom h y.hom x) = 1 →
        abelianModPowerMk _ ℓ x = 1)
    (ht : ∀ x : TopologicalAbelianization π₁ᵉᵗ(z.hom), x ^ ℓ = 1 → x = 1)
    (σ : Gal(L/k)) :
    let := QuasiCompact.compactSpace_of_compactSpace p
    let := quasiSeparatedSpace_of_quasiSeparated p
    let := GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ k L) p)
    let u := Limits.pullback.snd (ξ K M) q
    let F := geometricAbelianGaloisAction k L Z p z.hom σ
    ∃ (a : π₁ᵉᵗ(y.hom) →ₜ* π₁ᵉᵗ(z.hom)) (g : π₁ᵉᵗ(y.hom ≫ u)),
      (∀ m : ℕ, Function.Bijective (abelianModPowerMap (ℓ ^ m) a)) ∧
      ∀ x, ∃ x',
        fundamentalGroupHom u y.hom x' = g * fundamentalGroupHom u y.hom x * g⁻¹ ∧
        F (TopologicalAbelianization.mk _ (a x)) = TopologicalAbelianization.mk _ (a x') := by
  intro _ _ _ u F
  let r := Limits.pullback.snd (ξ k L) p
  let y' := y.hom ≫ u
  let z' := z.hom ≫ r
  let I := fundamentalGroupHom i y'
  let J := fundamentalGroupHom j z'
  let U := fundamentalGroupHom u y.hom
  let R := fundamentalGroupHom r z.hom
  let t := (nonempty_fiber_iso (y' ≫ i) (z' ≫ j)).some
  let d := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp I
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated q
  have : ConnectedSpace ↥(Limits.pullback (ξ K M) q) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ K M) q)
  obtain ⟨hR, hsur, _⟩ := arithmetic_exactSequence_of_isSepClosure k L Z p z.hom
  have hd : Function.Surjective d := t.conjAut.surjective.comp
    (fundamentalGroupHom_surjective_of_arithmetic_fibre f w q i hi (ξ K M) y hw)
  have he : (d.comp U).toMonoidHom.range = (J.comp R).toMonoidHom.range := by
    have he₁ := arithmetic_fibre_geometric_range_after_path f w q i hi (ξ K M) y (z' ≫ j) t
    have he₂ := arithmetic_fibre_geometric_range_after_path f v p j hj (ξ k L) z
      (z' ≫ j) (Iso.refl _)
    refine he₁.trans (he₂.symm.trans ?_)
    apply congrArg (fun h : π₁ᵉᵗ(z.hom) →ₜ* π₁ᵉᵗ(z' ≫ j) ↦ h.toMonoidHom.range)
    apply ContinuousMonoidHom.ext
    intro x
    apply Aut.ext
    change ((Iso.refl (fiber (z' ≫ j))).conjAut (J (R x))).asIso = (J (R x)).asIso
    rw [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  have hk (x) (hx : (d.comp U) x = 1) : abelianModPowerMk _ ℓ x = 1 := by
    apply hker x
    apply t.conjAut.injective
    rw [map_one]
    exact hx
  obtain ⟨a, ha, hb⟩ := exists_power_comparison_of_range_eq (d.comp U) (J.comp R)
    (hinj.comp hR) he ℓ hk ht
  obtain ⟨b, rfl⟩ := hsur σ
  obtain ⟨g, hg⟩ := hd (J b)
  refine ⟨a, g, hb, fun x ↦ ?_⟩
  let P := fundamentalGroupHom q y'
  have hP : P.toMonoidHom.ker = U.toMonoidHom.range :=
    fundamentalGroupHom_constantField_ker_eq_range_of_isAlgClosure K M T q y.hom
  have hx : U x ∈ P.toMonoidHom.ker := by rw [hP]; exact ⟨x, rfl⟩
  have hx' : g * U x * g⁻¹ ∈ P.toMonoidHom.ker :=
    (inferInstance : P.toMonoidHom.ker.Normal).conj_mem _ hx g
  rw [hP] at hx'
  obtain ⟨x', hx'⟩ := hx'
  refine ⟨x', hx', geometricAbelianGaloisAction_mk_of_conjugate k L Z p z.hom b _ _ ?_⟩
  change U x' = g * U x * g⁻¹ at hx'
  change R (a x') = b * R (a x) * b⁻¹
  apply hinj
  change J (R (a x')) = J (b * R (a x) * b⁻¹)
  have hc (x) : J (R (a x)) = d (U x) := ha x
  rw [hc, hx', map_mul, map_mul, map_inv, hg, map_mul, map_mul, map_inv, hc]

end AlgebraicGeometry.FiniteEtale
