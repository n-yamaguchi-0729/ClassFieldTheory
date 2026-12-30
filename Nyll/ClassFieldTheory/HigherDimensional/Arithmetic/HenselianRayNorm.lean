/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianRay
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Norm

/-! # Norms and henselian reductions at finite levels

Norms descend along any pair of compatible full moduli. No Galois
hypothesis is required, nor any restriction on the real signs beyond
the local compatibility of the given moduli.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V

open RayClass

variable (m : Modulus K) (n : Modulus L)
    (hm : ∀ v ∈ U, m.finitePart v = 0) (hn : ∀ w ∈ V, n.finitePart w = 0)
    (hc : n.NormCompatible m)

theorem rayClassNorm_boundaryReduction (a : B) :
    rayClassNorm hc (boundaryReduction L V n hn a) =
      boundaryReduction K U m hm (classNorm K L U V h a) := by
  obtain ⟨x, rfl⟩ := surjective_fromIdeleClass L V a
  rfl

theorem rayClassNorm_henselianBoundaryReduction (a : henselianClasses L V) :
    rayClassNorm hc (henselianBoundaryReduction L V n hn a) =
      henselianBoundaryReduction K U m hm (henselianNorm K L U V h a) :=
  rayClassNorm_boundaryReduction K L U V h m n hm hn hc a.val

include hc in
theorem henselianRayRelations_le_comap :
    henselianRayRelations L V n ≤ (henselianRayRelations K U m).comap
      (henselianNorm K L U V h).toMonoidHom := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨⟨IdeleGroup.norm K L a, norm_mem_henselianIdeles K L U V h a a.property⟩,
    hc.ideleCongruenceSubgroup_le ha, ?_⟩
  exact (henselianNorm_fromHenselianIdele K L U V h a).symm

/-- Pushforward modulo the congruence relations on henselian classes. -/
def henselianRayNorm :
    (henselianClasses L V ⧸ henselianRayRelations L V n) →*
      (henselianClasses K U ⧸ henselianRayRelations K U m) :=
  QuotientGroup.map _ _ (henselianNorm K L U V h).toMonoidHom
    (henselianRayRelations_le_comap K L U V h m n hc)

@[simp]
theorem henselianRayNorm_mk (a : henselianClasses L V) :
    henselianRayNorm K L U V h m n hc (QuotientGroup.mk a) =
      QuotientGroup.mk (henselianNorm K L U V h a) := rfl

variable (hU : Uᶜ.Finite) (hV : Vᶜ.Finite)

theorem henselianRayEquiv_norm (a : henselianClasses L V ⧸ henselianRayRelations L V n) :
    henselianRayEquiv K U m hm hU (henselianRayNorm K L U V h m n hc a) =
      rayClassNorm hc (henselianRayEquiv L V n hn hV a) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  change henselianRayEquiv K U m hm hU (henselianRayNorm K L U V h m n hc
      (QuotientGroup.mk x)) = rayClassNorm hc
        (henselianRayEquiv L V n hn hV (QuotientGroup.mk x))
  rw [henselianRayNorm_mk, henselianRayEquiv_mk, henselianRayEquiv_mk,
    rayClassNorm_henselianBoundaryReduction K L U V h m n hm hn hc]

theorem henselianRayEquiv_symm_norm (a : RayClassGroup n) :
    (henselianRayEquiv K U m hm hU).symm (rayClassNorm hc a) =
      henselianRayNorm K L U V h m n hc ((henselianRayEquiv L V n hn hV).symm a) := by
  apply (henselianRayEquiv K U m hm hU).symm_apply_eq.mpr
  rw [henselianRayEquiv_norm K L U V h m n hm hn hc hU hV, ContinuousMulEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
