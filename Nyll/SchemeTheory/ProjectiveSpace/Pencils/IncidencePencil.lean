/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurvePencil
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.OriginFibre
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilOpen
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceAssembly
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # The family of curves associated to a pencil on a surface -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Topology

namespace AlgebraicGeometry

open GoodNeighbourhood

attribute [local instance] Stacks.ChernCap42.isInvertible_sheafObj_modulePullback

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- A common rational zero yields a section of the incidence family, even
over a non-algebraically closed field. -/
theorem exists_section_incidence_of_basePoint {c : ℕ} (v : Fin c → Γ(L, ⊤))
    (w : Γ(L, ⊤)) (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _)
    (hv : ∀ i, Set.range a.base ⊆ ((zeroScheme X L (v i)).support : Set X))
    (hw : Set.range a.base ⊆ ((zeroScheme X L w).support : Set X)) :
    let I := partialIdeal _ (incidenceSection p L v w) c
    ∃ σ : 𝔸(ULift.{u} (Fin c); Spec (.of k)) ⟶ I.subscheme,
      σ ≫ I.subschemeι ≫ pullback.snd _ _ = 𝟙 _ ∧
      σ ≫ I.subschemeι ≫ pullback.fst _ _ =
        (𝔸(ULift.{u} (Fin c); Spec (.of k)) ↘ Spec (.of k)) ≫ a := by
  intro I
  let T := 𝔸(ULift.{u} (Fin c); Spec (.of k))
  let τ : T ⟶ Spec (.of k) := T ↘ Spec (.of k)
  let pr := pullback.fst p τ
  let f : T ⟶ pullback p τ := pullback.lift (τ ≫ a) (𝟙 T)
    (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  have hpr : f ≫ pr = τ ≫ a := pullback.lift_fst _ _ _
  have hz (t : Γ(L, ⊤)) (ht : Set.range a.base ⊆ ((zeroScheme X L t).support : Set X)) :
      pullbackGlobalSections f _ (pullbackGlobalSections pr L t) = 0 := by
    rw [← Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff,
      Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker, hpr,
      ← Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker]
    apply Stacks.Divisors.pullbackGlobalSections_comp_eq_zero
    exact pullbackGlobalSections_eq_zero_of_range_subset a L t ht
  have hk : I ≤ f.ker := by
    refine iSup₂_le fun i _ ↦ ?_
    refine (Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker _ _ _).1 ?_
    rw [incidenceSection, map_sub, SectionsEqualizer.pullbackGlobalSections_smul,
      hz _ (hv i), hz _ hw, smul_zero, sub_zero]
  let σ := IsClosedImmersion.lift I.subschemeι f (by rw [I.ker_subschemeι]; exact hk)
  refine ⟨σ, ?_, ?_⟩
  · rw [← Category.assoc, IsClosedImmersion.lift_fac]
    exact pullback.lift_snd _ _ _
  · rw [← Category.assoc, IsClosedImmersion.lift_fac]
    exact hpr

private theorem smoothAt_of_smooth {S : Scheme.{u}} (q : X ⟶ S) (I : X.IdealSheafData)
    (n : ℕ) [SmoothOfRelativeDimension n (I.subschemeι ≫ q)] {x : X} (hx : x ∈ I.support) :
    SubschemeSmoothAt q I n x := by
  rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨y, rfl, ⊤, trivial, ?_⟩
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + n)
      ((⊤ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ q))

private theorem pencil_smoothAt (d : ℕ) [SmoothOfRelativeDimension (d + 1) p]
    (v : Fin 1 → Γ(L, ⊤))
    (hs : SmoothOfRelativeDimension d ((partialIdeal L v 1).subschemeι ≫ p))
    {x : X} (hx : x ∈ (partialIdeal L v 1).support) (m : ℕ) (hm : m ≤ 1) :
    SubschemeSmoothAt p (partialIdeal L v m) (d + 1 - m) x := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · rw [partialIdeal_zero]
    have : IsIso (⊥ : X.IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).2 rfl
    have : SmoothOfRelativeDimension (d + 1) ((⊥ : X.IdealSheafData).subschemeι ≫ p) :=
      by simpa only [zero_add] using (inferInstance :
        SmoothOfRelativeDimension (0 + (d + 1)) ((⊥ : X.IdealSheafData).subschemeι ≫ p))
    exact smoothAt_of_smooth p ⊥ (d + 1) (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  · have he : m = 1 := le_antisymm hm h
    subst m
    exact smoothAt_of_smooth p _ d hx

private theorem incidence_fiber {P T : Scheme.{u}} (q : P ⟶ T) (I : P.IdealSheafData)
    (s : T) (ι : X ⟶ P) (q₀ : X ⟶ Spec (T.residueField s))
    (hF : IsPullback ι q₀ q (T.fromSpecResidueField s)) (pr : P ⟶ X)
    (hpr : ι ≫ pr = 𝟙 X) (D : X.IdealSheafData) [IsIntegral D.subscheme]
    (hD : I.comap ι = D) :
    let π := I.subschemeι ≫ q
    let i := I.subschemeι ≫ pr
    _root_.IsPreconnected (π.base ⁻¹' {s}) ∧
      (∀ y : I.subscheme, π y = s →
        ∃ z : D.subscheme, ι (D.subschemeι z) = I.subschemeι y) ∧
      ∀ x : X, x ∈ D.support ↔ ∃ y : I.subscheme, i y = x ∧ π y = s := by
  intro π i
  have hι (x : X) : q (ι x) = s := by
    rw [← Scheme.Hom.comp_apply, hF.w, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hmem (x : X) : ι x ∈ (I.support : Set P) ↔ x ∈ (D.support : Set X) := by
    rw [← hD, Scheme.IdealSheafData.support_comap]
    rfl
  have hr (y : I.subscheme) : π y = s ↔
      I.subschemeι y ∈ Set.range (D.subschemeι ≫ ι).base := by
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := exists_eq_of_isPullback_fromSpecResidueField hF (I.subschemeι y) hy
      have hC : x ∈ Set.range D.subschemeι.base := by
        rw [Scheme.IdealSheafData.range_subschemeι, ← hmem, hx,
          ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hC
      exact ⟨z, hx⟩
    · rintro ⟨z, hz⟩
      change q (I.subschemeι y) = s
      rw [← hz]
      exact hι _
  refine ⟨?_, fun y ↦ (hr y).mp, fun x ↦ ?_⟩
  · have hh : π.base ⁻¹' {s} = I.subschemeι.base ⁻¹' Set.range (D.subschemeι ≫ ι).base :=
      Set.ext hr
    rw [hh]
    apply (isPreconnected_range (D.subschemeι ≫ ι).continuous).preimage_of_isClosedMap
      I.subschemeι.isClosedEmbedding.injective I.subschemeι.isClosedMap
    rintro _ ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.comp_apply, hmem,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  · constructor
    · intro hx
      obtain ⟨y, hy⟩ : ι x ∈ Set.range I.subschemeι.base := by
        rw [Scheme.IdealSheafData.range_subschemeι, hmem]
        exact hx
      refine ⟨y, ?_, (congrArg (fun t ↦ q t) hy).trans (hι x)⟩
      change pr (I.subschemeι y) = x
      rw [hy, ← Scheme.Hom.comp_apply, hpr]
      rfl
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨z, hz⟩ := (hr y).mp hy
      change pr (I.subschemeι y) ∈ (D.support : Set X)
      rw [← hz, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpr,
        ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩

/-- The whole distinguished fibre of an incidence pencil is in the
smooth locus if the initial member is smooth of the expected dimension.
The point of the parameter line is identified with the origin. -/
theorem exists_smooth_incidence_origin (d : ℕ) [SmoothOfRelativeDimension (d + 1) p] [Smooth p]
    [IsLocallyNoetherian (pullback p (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)))]
    (u : Fin 1 → Γ(L, ⊤)) (w : Γ(L, ⊤)) [IsIntegral (partialIdeal L u 1).subscheme]
    (hsD : SmoothOfRelativeDimension d ((partialIdeal L u 1).subschemeι ≫ p)) :
    let I := partialIdeal _ (incidenceSection p L u w) 1
    let π := I.subschemeι ≫ pullback.snd _ _
    let i := I.subschemeι ≫ pullback.fst _ _
    ∃ s, (∀ a : Spec (.of k), origin 1 a = s) ∧
      _root_.IsPreconnected (π.base ⁻¹' {s}) ∧
      (∀ x : X, x ∈ (partialIdeal L u 1).support ↔ ∃ y : I.subscheme, i y = x ∧ π y = s) ∧
      ∀ y : I.subscheme, π y = s → y ∈ π.smoothLocus ∧
        topologicalKrullDimAt (π.fiber (π y)) (π.asFiber y) = (d : WithBot ℕ∞) := by
  intro I π i
  let D := partialIdeal L u 1
  let T := 𝔸(ULift.{u} (Fin 1); Spec (.of k))
  let τ : T ⟶ Spec (.of k) := T ↘ Spec (.of k)
  let pr := pullback.fst p τ
  let q := pullback.snd p τ
  obtain ⟨s, α, hα⟩ := exists_iso_fromSpecResidueField_of_comp_eq_id k τ (origin 1)
    (AffineSpace.homOfVector_over _ _)
  let ι := originSection p 1
  have hF := isPullback_originSection_fromSpecResidueField p 1 α hα
  obtain ⟨hcπ, hr, hf⟩ := incidence_fiber q I s ι (p ≫ α.hom) hF pr
    (originSection_fst p 1) D (comap_partialIdeal_incidenceSection_originSection p L u w 1)
  refine ⟨s, ?_, hcπ, hf, ?_⟩
  · intro a
    rw [← hα, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  intro y hy
  obtain ⟨z, hz⟩ := hr y hy
  let x := D.subschemeι z
  have hx : x ∈ D.support := by
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hfl : ∀ J : (pullback p τ).IdealSheafData, J = ⊥ ⊔ I →
      ∃ (Q : Scheme.{u}) (o : Q ⟶ J.subscheme), IsOpenImmersion o ∧
        ι x ∈ Set.range (o ≫ J.subschemeι).base ∧ Flat (o ≫ J.subschemeι ≫ q) := by
    intro J hJ
    subst J
    refine exists_flat_sup_incidence p L u w α hα ⊥ ⊥
      (Scheme.IdealSheafData.map_gc _).l_bot x (d + 1) (by omega) ?_ ?_
    · have : IsIso (⊥ : (pullback p τ).IdealSheafData).subschemeι :=
        (Scheme.isIso_subschemeι_iff_eq_bot _).2 rfl
      refine ⟨(⊥ : (pullback p τ).IdealSheafData).subscheme, 𝟙 _, inferInstance, ?_, ?_⟩
      · rw [Category.id_comp, Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.support_bot]
        trivial
      · rw [Category.id_comp]
        infer_instance
    · intro m hm
      rw [bot_sup_eq]
      exact pencil_smoothAt p L d u hsD hx m hm
  obtain ⟨Q, o, ho, hyo, hfo⟩ := hfl I (bot_sup_eq _).symm
  have hsm : SubschemeSmoothAt (p ≫ α.hom) (I.comap ι) d x := by
    rw [show I.comap ι = D from comap_partialIdeal_incidenceSection_originSection p L u w 1]
    exact (smoothAt_of_smooth p D d hx).comp_isIso p α.hom
  obtain ⟨y', hy', hsm', hd⟩ :=
    exists_mem_smoothLocus_of_isPullback q I s ι (p ≫ α.hom) hF x d o hyo hsm
  have he : y' = y := I.subschemeι.isClosedEmbedding.injective (hy'.trans hz)
  subst y'
  exact ⟨hsm', hd⟩

private theorem horizontal_of_mark {Y T : Scheme.{u}} [IsIntegral T]
    (hd : topologicalKrullDim T = 1) (i : Y ⟶ X) (π : Y ⟶ T) (s : T)
    (V : X.Opens) (j : V.toScheme ⟶ Y) (hj : j ≫ i = V.ι)
    (D : Set X) (hf : ∀ x, x ∈ D ↔ ∃ y : Y, i y = x ∧ π y = s)
    (hxy : ∀ x ∈ D, x ∈ V → ∃ z : V.toScheme, i (j z) = x ∧ π (j z) = s)
    (η : X) (hηD : η ∉ D) (hspec : ∃ x : X, η ⤳ x ∧ x ∈ D ∧ x ∈ V) :
    ∃ e : V.toScheme, i (j e) = η ∧ π (j e) = genericPoint T := by
  obtain ⟨x, hx, hxD, hxV⟩ := hspec
  obtain ⟨b, hb, hb'⟩ := hxy x hxD hxV
  let e : V.toScheme := ⟨η, hx.mem_open V.isOpen hxV⟩
  have he : i (j e) = η := by
    rw [← Scheme.Hom.comp_apply, hj]
    rfl
  have hspec' : e ⤳ b := by
    apply V.ι.isOpenEmbedding.isInducing.specializes_iff.mp
    rw [← hj, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he, hb]
    exact hx
  refine ⟨e, he, ?_⟩
  by_contra h
  have hcl := Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
    T hd h
  have heq : π (j b) = π (j e) :=
    (hspec'.map (j ≫ π).continuous).mem_closed hcl rfl
  exact hηD ((hf η).2 ⟨j e, he, heq.symm.trans hb'⟩)

/-- Two sections of the same invertible sheaf on a projective smooth
surface define a pointed fibration if the first cuts out a smooth integral
curve, the second is nonzero somewhere on that curve, and their intersection
contains a rational point. No transversality of the base locus is required. -/
theorem PointedCurveFibration.of_sections [IsIntegral X] [SmoothOfRelativeDimension 2 p]
    (hp : IsProjectiveMorphism p) (v w : Γ(L, ⊤))
    (hs : SmoothOfRelativeDimension 1 ((zeroScheme X L v).subschemeι ≫ p))
    (hc : IsIntegral (zeroScheme X L v).subscheme)
    (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _)
    (hv : Set.range a.base ⊆ ((zeroScheme X L v).support : Set X))
    (hw : Set.range a.base ⊆ ((zeroScheme X L w).support : Set X))
    (hne : ∃ x ∈ (zeroScheme X L v).support, x ∉ (zeroScheme X L w).support) :
    ∃ F : PointedCurveFibration p, F.σ ≫ F.i = F.toBase ≫ a ∧
      ∀ η : X, η ∉ (zeroScheme X L v).support →
        (∃ x : X, η ⤳ x ∧ x ∈ (zeroScheme X L v).support ∧ x ∉ (zeroScheme X L w).support) →
        ∃ z : F.U, F.i (F.e z) = η ∧
          ∀ O : F.W.Opens, O.carrier.Nonempty → F.π (F.e z) ∈ O := by
  let u : Fin 1 → Γ(L, ⊤) := fun _ ↦ v
  let D := partialIdeal L u 1
  have hD : D = zeroScheme X L v := partialIdeal_singleton L v
  have hsD : SmoothOfRelativeDimension 1 (D.subschemeι ≫ p) := hD.symm ▸ hs
  have : IsIntegral D.subscheme := hD.symm ▸ hc
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  let T := 𝔸(ULift.{u} (Fin 1); Spec (.of k))
  let τ : T ⟶ Spec (.of k) := T ↘ Spec (.of k)
  let pr := pullback.fst p τ
  let q := pullback.snd p τ
  have : IsLocallyNoetherian (pullback p τ) := LocallyOfFiniteType.isLocallyNoetherian (pr ≫ p)
  let I := partialIdeal _ (incidenceSection p L u w) 1
  let π := I.subschemeι ≫ q
  let i := I.subschemeι ≫ pr
  have hπ : IsProjectiveMorphism π :=
    Stacks.SectionsVanishingOnSubscheme.isProjectiveMorphism_comp_of_isClosedImmersion _
      (hp.baseChange τ)
  have hi : i ≫ p = π ≫ τ := by
    rw [show i = I.subschemeι ≫ pr from rfl, show π = I.subschemeι ≫ q from rfl,
      Category.assoc, Category.assoc, pullback.condition]
  have hclosed : IsClosedImmersion (pullback.lift i π hi) := by
    have he : pullback.lift i π hi = I.subschemeι :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [he]
    infer_instance
  obtain ⟨σ, hσ, hiσ⟩ := exists_section_incidence_of_basePoint p L u w a ha (fun _ ↦ hv) hw
  obtain ⟨s, -, hcπ, hf, hsπ⟩ := exists_smooth_incidence_origin p L 1 u w hsD
  let V : X.Opens := ⟨((zeroScheme X L w).support : Set X)ᶜ,
    (zeroScheme X L w).support.isClosed.isOpen_compl⟩
  obtain ⟨j, hjo, hj, hjr⟩ := exists_isOpenImmersion_incidence p L u w V (fun _ h ↦ h)
  have : IsOpenImmersion (j ≫ i) := by rw [show j ≫ i = V.ι from hj]; infer_instance
  have hxy (x : X) (hx : x ∈ D.support) (hV : x ∈ V) :
      ∃ z : V.toScheme, i (j z) = x ∧ π (j z) = s := by
    obtain ⟨y, hyx, hys⟩ := (hf x).mp hx
    obtain ⟨z, hz⟩ : y ∈ Set.range j.base := by
      rw [hjr]
      change i y ∈ V
      rwa [hyx]
    refine ⟨z, ?_⟩
    rw [hz]
    exact ⟨hyx, hys⟩
  obtain ⟨x, hx, hwx⟩ := hne
  obtain ⟨z, -, hz⟩ := hxy x (by rw [hD]; exact hx) hwx
  obtain ⟨F, hF, hη⟩ := PointedCurveFibration.of_affineLine p π hπ σ hσ i hi hclosed a hiσ j s
    hcπ ⟨z, hz⟩ hsπ
  refine ⟨F, hF, ?_⟩
  intro η hηD hspec
  have : SmoothOfRelativeDimension 1 τ := AffineSpace.smoothOfRelativeDimension_fin 1
  have hdim : topologicalKrullDim T = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension τ 1
  rw [← hD] at hηD hspec
  obtain ⟨e, he, hgen⟩ := horizontal_of_mark hdim i π s V j hj D.support hf hxy η hηD hspec
  rw [← he]
  exact hη e hgen

end AlgebraicGeometry
