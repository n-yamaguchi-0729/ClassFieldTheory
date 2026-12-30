/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.AmpleMember
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.JetGeneration
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedMembers
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.PencilAvoidance
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProjectiveEquivalence
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

/-! # Smooth ample sections through finitely many closed points

Choose the linear system of high-degree sections vanishing on the given
reduced finite subscheme. Bertini on the complement and the first-jet
condition at each marked point define nonempty opens in a common affine
parameter space. We find a point of their intersection over a finite field
extension whose degree is coprime to a prescribed integer.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.SectionsVanishingOnSubscheme

namespace AlgebraicGeometry

open scoped Scheme.Modules

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}

/-- The zero scheme of a nonzero section of an ample invertible sheaf can
be chosen smooth and geometrically integral through the entire inverse image
of two disjoint finite sets of closed points. The field extension has degree
coprime to `m`, and connected finite étale covers stay connected. A second
section vanishes on the first set and avoids the second set. -/
theorem exists_smooth_ample_pencil_coprime_through (p : X ⟶ Spec (.of k))
    [sm : Smooth p] [pr : IsProper p] [gi : GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((d + 2 : ℕ) : WithBot ℕ∞))
    {S T : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hT : T.Finite) (hcT : ∀ x ∈ T, IsClosed ({x} : Set X)) (hST : Disjoint S T)
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let P := pullback p t
      ∃ (M : P.Modules) (_ : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M)
        (s : Γ(M, ⊤)),
        let j := (zeroScheme P M s).subschemeι
        let q := j ≫ pullback.snd p t
        Scheme.Modules.IsAmple P M ∧ s ≠ 0 ∧
        Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim (zeroScheme P M s).subscheme = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
        (∀ x, pullback.fst p t x ∈ S ∪ T → x ∈ Set.range j) ∧
        (∀ {V : Scheme.{u}} (g : V ⟶ P) [IsFinite g] [Etale g] [ConnectedSpace V],
          ConnectedSpace ↑(pullback j g)) ∧
        ∃ w : Γ(M, ⊤), (∀ x, pullback.fst p t x ∈ S → x ∈ (zeroScheme P M w).support) ∧
          ∀ x, pullback.fst p t x ∈ T → x ∉ (zeroScheme P M w).support := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set X).Nonempty) isClosed_univ.isLocallyClosed
  have hc' (x : X) (hx : x ∈ insert z (S ∪ T)) : IsClosed ({x} : Set X) := by
    rcases hx with rfl | hx
    · exact hz
    exact hx.elim (hc x) (hcT x)
  obtain ⟨I, hsupp, hst⟩ := exists_idealSheafData_of_finite_closed ((hS.union hT).insert z) hc'
  obtain ⟨L, hLinv, _, hL⟩ :=
    Stacks.Algebraization.exists_isRelativelyAmple_of_isProjective k p hp.isProjective
  let : IsInvertibleModule X L := hLinv
  have hd0 : topologicalKrullDim X ≠ 0 := by
    rw [hd]
    exact_mod_cast (Nat.succ_ne_zero (d + 1))
  obtain ⟨n₀, hn₀⟩ := exists_bound_nonzero_jet k p hd0 L hL I ((hS.union hT).insert z) hc' hst
  obtain ⟨n₁, hn₁⟩ := exists_bound_generatesOffSupport_and_isImmersion k p I hL
  have hSc : IsClosed S := by
    rw [← S.biUnion_of_singleton]
    exact hS.isClosed_biUnion hc
  obtain ⟨n₂, hn₂⟩ := exists_bound_section_avoiding p L hL hSc hT hcT hST
  let n := max 1 (max n₀.toNat (max n₁.toNat n₂.toNat))
  have hn : 1 ≤ n := le_max_left _ _
  have hj := hn₀ n (by omega)
  obtain ⟨hgen, himm⟩ := hn₁ n (by omega)
  obtain ⟨w, hw, hnw⟩ := hn₂ n (by omega)
  let D := familyDivisorsOnX k p I (L := L) n
  have : Smooth D.toBase := sm
  have : IsProper D.toBase := pr
  have : GeometricallyIntegral D.toBase := gi
  have hM : Scheme.Modules.IsAmple D.X D.L :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X (tensorPowModule X L (n : ℤ))).1
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L n hn hL)
  obtain ⟨K, fld, fin, alg, cop, a, hnz, hsm⟩ :=
    exists_smooth_nonzero_coprime_through k p I n hgen (fun N b ↦ (himm N b).1)
      (by rw [hsupp]; exact (hS.union hT).insert z) (by rw [hsupp]; exact Set.insert_nonempty _ _)
      (fun x hx ↦ hc' x (by rw [← hsupp]; exact hx))
      (fun x hx ↦ hj x (by rw [← hsupp]; exact hx)) m hm
  obtain ⟨hg, he, hconn⟩ := specializedDivisor_of_smooth_of_ne_zero D K hM hd a hnz hsm
  let j := (D.specializedDivisor K a).subschemeι
  have hp' : IsProjectiveMorphism (D.baseChangeToSpec K) :=
    hp.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨r, b, hb, heq⟩ := hp'
  have hpr : IsProjectiveMorphism (j ≫ D.baseChangeToSpec K) :=
    ⟨r, j ≫ b, inferInstance, by rw [Category.assoc, heq]⟩
  let w' := pullbackGlobalSections (D.baseChangeToX K) D.L w
  let M := (Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L
  have := D.isInvertible
  have hinv : SheafOfModules.IsInvertible (D.baseChange K).sheaf.obj
      (D.baseChange K).ringCatSheaf.property M :=
    @Stacks.Divisors.pullback_isInvertible _ _ (D.baseChangeToX K) D.L D.isInvertible
  have hw' (x : D.baseChange K) : x ∈ (zeroScheme _ M w').support ↔
      D.baseChangeToX K x ∈ (zeroScheme _ D.L w).support := by
    rw [show zeroScheme _ M w' = (zeroScheme _ D.L w).comap (D.baseChangeToX K) from
      Stacks.Divisors.zeroScheme_pullback _ _ _, Scheme.IdealSheafData.support_comap]
    rfl
  refine ⟨K, fld, fin, alg, cop, M, hinv, D.specializedSection K a,
    isAmple_specializedDivisor_module D K hM, hnz, hsm, hg, hpr, he, ?_, hconn,
    w', fun x hx ↦ (hw' x).2 (hw hx), fun x hx ↦ (hw' x).not.mpr (hnw _ hx)⟩
  · intro x hx
    change x ∈ Set.range (D.specializedDivisor K a).subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι]
    apply mem_specializedDivisor_of_mem_support k p I (L := L) n K a
    rw [← SetLike.mem_coe, hsupp]
    exact Set.mem_insert_of_mem _ hx

/-- The zero scheme of a nonzero section of an ample invertible sheaf can
be chosen smooth and geometrically integral through the entire inverse image
of a prescribed finite set of closed points. The field extension has degree
coprime to `m`, and connected finite étale covers stay connected. -/
theorem exists_smooth_ample_section_coprime_through (p : X ⟶ Spec (.of k))
    [sm : Smooth p] [pr : IsProper p] [gi : GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((d + 2 : ℕ) : WithBot ℕ∞))
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let P := pullback p t
      ∃ (M : P.Modules) (_ : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M)
        (s : Γ(M, ⊤)),
        let j := (zeroScheme P M s).subschemeι
        let q := j ≫ pullback.snd p t
        Scheme.Modules.IsAmple P M ∧ s ≠ 0 ∧
        Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim (zeroScheme P M s).subscheme = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
        (∀ x, pullback.fst p t x ∈ S → x ∈ Set.range j) ∧
        ∀ {V : Scheme.{u}} (g : V ⟶ P) [IsFinite g] [Etale g] [ConnectedSpace V],
          ConnectedSpace ↑(pullback j g) := by
  obtain ⟨K, fld, fin, alg, cop, M, inv, s, hM, hn, hs, hg, hpr, he, hr, hconn, -⟩ :=
    exists_smooth_ample_pencil_coprime_through p hp hd hS hc Set.finite_empty
      (fun _ h ↦ h.elim) (Set.disjoint_left.mpr fun _ _ h ↦ h.elim) m hm
  rw [Set.union_empty] at hr
  exact ⟨K, fld, fin, alg, cop, M, inv, s, hM, hn, hs, hg, hpr, he, hr, hconn⟩

/-- A smooth projective section of codimension one through the prescribed points,
with no choice of line bundle in the conclusion. -/
theorem exists_smooth_section_coprime_through (p : X ⟶ Spec (.of k))
    [sm : Smooth p] [pr : IsProper p] [gi : GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((d + 2 : ℕ) : WithBot ℕ∞))
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (j : Y ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
        let q := j ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        IsClosedImmersion j ∧ Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim Y = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
        (∀ x, pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k K))) x ∈ S →
          x ∈ Set.range j) ∧
        ∀ {V : Scheme.{u}} (g : V ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))))
          [IsFinite g] [Etale g] [ConnectedSpace V], ConnectedSpace ↑(pullback j g) := by
  obtain ⟨K, fld, fin, alg, cop, M, inv, s, _, _, hs, hg, hpr, he, hr, hconn⟩ :=
    exists_smooth_ample_section_coprime_through p hp hd hS hc m hm
  exact ⟨K, fld, fin, alg, cop, _, (zeroScheme _ M s).subschemeι, inferInstance,
    hs, hg, hpr, he, hr, hconn⟩

end AlgebraicGeometry
