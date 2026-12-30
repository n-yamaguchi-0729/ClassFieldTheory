/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerCover
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormExistence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RealConjugation

/-! # Archimedean classes detected by real inertia on an arbitrary number ring -/

public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open GlobalClassFieldTheory.GlobalClassFields

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Ω" => SeparableClosure K

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale
attribute [local instance] IsAlgClosed.ulift

/-- A criterion in terms of real geometric points alone, with no ray
modulus or finite extension appearing in the statement. -/
theorem boundaryClasses_le_iff_realSymbol [Surjective j] (H : Subgroup C)
    (ho : IsOpen (H : Set C)) :
    boundaryClasses K U ≤ H ↔
      ∀ (x : Spec (.of (ULift.{u} ℂ)) ⟶ X) (hx : IsRealPoint x) (a : C),
        curveReciprocity K j x a = realSymbol hx x → a ∈ H := by
  have hu : U = Set.univ := Set.eq_univ_of_forall fun v => j.surjective _
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr
    ⟨inferInstance, inferInstance⟩
  obtain ⟨E, hE, ha, hi, hf, he⟩ := (isOpen_iff_norm K j H).mp ho
  let := NumberField.of_module_finite K E
  let b := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
  let f := pullback.snd b j
  let W : FiniteEtale X := FiniteEtale.mk f
  let i : W.left ⟶ Spec (.of (𝓞 E)) := pullback.fst b j
  have : IsIntegral W.left := hi
  have : IsIso i := inferInstanceAs (IsIso (pullback.fst b j))
  obtain ⟨_, _⟩ := integerCover_abelian K E j W i pullback.condition.symm
  have hn : H.comap (fromIdeleClass K U).toMonoidHom = (ideleClassNorm K E).range := by
    rw [← he]
    exact (norm_comap_iff_etale K j E).mpr hf
  rw [boundaryClasses_le_norm_iff K E _ hu H hn, ← splitsAtRealPoints_pullback_iff K E j]
  let y := W.left.algClosedPointHom (Classical.arbitrary W.left)
  have hk (x : Spec (.of (ULift.{u} ℂ)) ⟶ X) (hx : IsRealPoint x) (a : C)
      (h : curveReciprocity K j x a = realSymbol hx x) :
      a ∈ H ↔ ∀ v : Spec (.of (ULift.{u} ℂ)) ⟶ W.left, v ≫ W.hom = x → IsRealPoint v := by
    rw [← realSymbol_mem_iff hx x W y, ← h, ← he]
    exact SetLike.ext_iff.mp
      (comap_normSubgroup K E j i W.hom pullback.condition.symm x y).symm a
  constructor
  · intro hs x hx a h
    apply (hk x hx a h).mpr
    intro v hv
    apply hs v
    change IsRealPoint (v ≫ W.hom)
    rwa [hv]
  · intro h v hv
    obtain ⟨a, hq⟩ := curveReciprocity_surjective K j _ (realSymbol hv (v ≫ f))
    exact (hk (v ≫ f) hv a hq).mp (h _ hv a hq) v rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
