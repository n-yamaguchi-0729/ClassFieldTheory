/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.RealPoints
public import Nyll.SchemeTheory.RingTheory.RealSpecialization.Complex
public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
import Nyll.SchemeTheory.Etale.ClosedNeighborhoodLift

/-! # Real splitting can be tested at algebraic real points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits RealSpecialization
open scoped ComplexConjugate

namespace AlgebraicGeometry

/-- Inclusion of the real algebraic numbers in the complex numbers,
in the universe of the schemes. -/
def algebraicRealEmbedding : ULift.{u} AlgebraicReal →+* ℂ :=
  Complex.ofRealHom.comp ((algebraMap AlgebraicReal ℝ).comp ULift.ringEquiv.toRingHom)

theorem algebraicReal_isAlgebraic : Algebra.IsAlgebraic ℚ (ULift.{u} AlgebraicReal) := by
  let e : ULift.{u} AlgebraicReal →ₐ[ℚ] AlgebraicReal :=
    { ULift.ringEquiv.toRingHom with commutes' := fun x => map_ratCast _ x }
  exact Algebra.IsAlgebraic.of_injective e e.injective

theorem isRealPoint_algebraicRealEmbedding :
    IsRealPoint (complexPoint algebraicRealEmbedding.{u}) :=
  (isRealPoint_complexPoint_iff _).mpr fun _ => Complex.conj_ofReal _

private theorem algebraicReal_factor {R : Type u} [CommRing R] (φ : R →+* ℂ)
    (h : ∀ x, ∃ r : AlgebraicReal, φ x = (r : ℝ)) :
    ∃ a : Spec (.of (ULift.{u} AlgebraicReal)) ⟶ Spec (.of R),
      complexPoint algebraicRealEmbedding ≫ a = complexPoint φ := by
  choose f hf using h
  let e := algebraicRealEmbedding.{u}
  let g (x : R) : ULift.{u} AlgebraicReal := ULift.up (f x)
  have hg (x) : e (g x) = φ x := (hf x).symm
  let a : R →+* ULift.{u} AlgebraicReal :=
    { toFun := g
      map_zero' := e.injective (by rw [hg, map_zero, map_zero])
      map_one' := e.injective (by rw [hg, map_one, map_one])
      map_add' := fun x y => e.injective (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun x y => e.injective (by rw [hg, map_mul, map_mul, hg, hg]) }
  exact ⟨Spec.map (CommRingCat.ofHom a), (complexPoint_comp e a).trans
    (congrArg complexPoint (RingHom.ext hg))⟩

private theorem nonreal_on_spec {R S : Type u} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ S] (f : Spec (.of S) ⟶ Spec (.of R))
    (y : Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of S))
    (h : IsRealPoint (y ≫ f)) (hn : ¬ IsRealPoint y) :
    ∃ (v : Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of S))
      (x : Spec (.of (ULift.{u} AlgebraicReal)) ⟶ Spec (.of R)),
      ¬ IsRealPoint v ∧ v ≫ f = complexPoint algebraicRealEmbedding ≫ x := by
  obtain ⟨φ, rfl⟩ := complexPoint_surjective S y
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  change IsRealPoint (complexPoint φ ≫ Spec.map (CommRingCat.ofHom a.hom)) at h
  rw [complexPoint_comp, isRealPoint_complexPoint_iff] at h
  rw [isRealPoint_complexPoint_iff] at hn
  obtain ⟨z, hz⟩ := not_forall.mp hn
  obtain ⟨ψ, he, hr⟩ := exists_nonreal_specialization φ z hz
  obtain ⟨x, hx⟩ := algebraicReal_factor (ψ.comp a.hom) (fun t => hr _ (h t))
  exact ⟨complexPoint ψ, x, fun hv => he ((isRealPoint_complexPoint_iff ψ).mp hv z),
    (complexPoint_comp ψ a.hom).trans hx.symm⟩

variable {X Y : Scheme.{u}}

/-- A nonreal lift above a real point specializes to a nonreal lift
above a real algebraic point. The complex point upstairs need not be
chosen over an algebraic closure of the generic field. -/
theorem exists_nonreal_above_algebraic (f : Y ⟶ X)
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    (hn : ¬ SplitsAtRealPoints f) :
    ∃ (v : Spec (.of (ULift.{u} ℂ)) ⟶ Y)
      (x : Spec (.of (ULift.{u} AlgebraicReal)) ⟶ X),
      ¬ IsRealPoint v ∧ v ≫ f = complexPoint algebraicRealEmbedding ≫ x := by
  obtain ⟨y, hy⟩ := not_forall.mp hn
  obtain ⟨hr, hne⟩ := not_imp.mp hy
  obtain ⟨a, x, hx⟩ := Etale.exists_affineCover_factor (y ≫ f)
  let i := X.affineCover.f a
  let u := pullback.lift y x hx.symm
  obtain ⟨b, z, hz⟩ := Etale.exists_affineCover_factor u
  let j := (pullback f i).affineCover.f b
  let l := j ≫ pullback.fst f i
  let r := j ≫ pullback.snd f i
  have hlu : z ≫ l = y := by
    unfold l j
    rw [← Category.assoc, hz]
    exact pullback.lift_fst _ _ _
  have hru : z ≫ r = x := by
    unfold r j
    rw [← Category.assoc, hz]
    exact pullback.lift_snd _ _ _
  have hs : IsRealPoint (z ≫ r) := by
    rw [hru, ← isRealPoint_comp_iff x i, hx]
    exact hr
  have ht : ¬ IsRealPoint z := fun h => hne (hlu ▸ h.comp l)
  have : IsOpenImmersion l := by unfold l j i; infer_instance
  have hlt : LocallyOfFiniteType (l ≫ q) := inferInstance
  have hm : Mono l := inferInstance
  have := (locallyOfFiniteType_integer_spec_iff (l ≫ q)).mp hlt
  obtain ⟨v, w, hv, he⟩ := nonreal_on_spec r z hs ht
  refine ⟨v ≫ l, w ≫ i, mt (@isRealPoint_comp_iff _ _ v l hm).mp hv, ?_⟩
  have hli : l ≫ f = r ≫ i := by simp only [l, r, Category.assoc, pullback.condition]
  calc
    _ = v ≫ l ≫ f := Category.assoc _ _ _
    _ = v ≫ r ≫ i := congrArg (v ≫ ·) hli
    _ = (v ≫ r) ≫ i := (Category.assoc _ _ _).symm
    _ = (complexPoint algebraicRealEmbedding ≫ w) ≫ i := congrArg (· ≫ i) he
    _ = _ := Category.assoc _ _ _

end AlgebraicGeometry
