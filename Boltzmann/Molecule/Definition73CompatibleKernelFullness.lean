module

public import Boltzmann.Molecule.Definition73DescendantKernelRecursion

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: removal of compatibility restriction for integrated top edges

This production module proves the exact simplifications available when both top
edges of the displayed atom belong to the integrated carrier `E_*`.  In that
case the fixed-end compatibility predicate imposes no condition: the local
phase--time compatibility set is the whole ambient carrier, its subtype is
measurably equivalent to that carrier, and restricting the raw atom kernel
loses no mass.  Fullness is recorded only as a sufficient corollary through
the already proved top-edge integration theorem.

These identities do not assert support for a non-integrated atom, Markov
normalization, schedule independence, or Proposition 7.5.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Exact carrier simplification -/

/-- If both displayed top edges are integrated, fixed-end compatibility
imposes no condition on the local phase--time output. -/
theorem compatibleLocalPhaseTimeOutputSet_eq_univ_of_topEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    presentation.compatibleLocalPhaseTimeOutputSet zFixed = Set.univ := by
  ext output
  simp only [Set.mem_univ, iff_true]
  exact presentation.outgoingPairCompatibleWithFixed_of_topEdgesIntegrated
    hintegrated zFixed output.1

/-- Fullness is a sufficient special case of integrated top edges. -/
theorem compatibleLocalPhaseTimeOutputSet_eq_univ_of_full
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    presentation.compatibleLocalPhaseTimeOutputSet zFixed = Set.univ :=
  presentation.compatibleLocalPhaseTimeOutputSet_eq_univ_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) zFixed

/-- Under integrated top edges, every ambient local phase--time output has a
canonical proof of compatibility with the fixed-end block. -/
def compatibleLocalPhaseTimeOutputOfTopEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (output : Definition73LocalPhaseTimeOutput d) :
    presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed :=
  ⟨output,
    presentation.outgoingPairCompatibleWithFixed_of_topEdgesIntegrated
      hintegrated zFixed output.1⟩

/-- The ambient local output and its compatibility subtype are measurably
equivalent when both top edges are integrated.  This is an explicit
representation bridge, not a normalization statement. -/
def topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73LocalPhaseTimeOutput d ≃ᵐ
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed where
  toEquiv :=
    { toFun :=
        presentation.compatibleLocalPhaseTimeOutputOfTopEdgesIntegrated
          hintegrated zFixed
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  measurable_toFun := measurable_id.subtype_mk
  measurable_invFun := measurable_subtype_coe

@[simp]
theorem topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible_apply_val
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
      hintegrated zFixed output).1 = output :=
  rfl

@[simp]
theorem topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible_symm_apply
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (output : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
      hintegrated zFixed).symm output = output.1 :=
  rfl

/-! ## Exact kernel and mass identities -/

/-- Mapping the compatible kernel back to the ambient output carrier recovers
the entire raw kernel when both top edges are integrated. -/
theorem definition73CompatibleAtomPhaseTimeKernel_map_val_eq_raw_of_topEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed).map Subtype.val =
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed := by
  rw [presentation.definition73CompatibleAtomPhaseTimeKernel_map_val
    epsilon zFixed]
  ext state measurableSet hmeasurableSet
  rw [Kernel.restrict_apply' _ _ _ hmeasurableSet,
    presentation.compatibleLocalPhaseTimeOutputSet_eq_univ_of_topEdgesIntegrated
      hintegrated zFixed]
  simp

/-- Fullness removes the compatibility restriction from the mapped atom
kernel. -/
theorem definition73CompatibleAtomPhaseTimeKernel_map_val_eq_raw_of_full
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed).map Subtype.val =
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed :=
  presentation.definition73CompatibleAtomPhaseTimeKernel_map_val_eq_raw_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) epsilon zFixed

/-- Under integrated top edges the compatibility restriction preserves the
exact total mass of every fixed-state raw atom fiber. -/
theorem definition73CompatibleAtomPhaseTimeKernel_apply_univ_eq_raw_of_topEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
        state Set.univ =
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed
        state Set.univ := by
  rw [presentation.definition73CompatibleAtomPhaseTimeKernel_apply_univ
    epsilon zFixed state,
    presentation.compatibleLocalPhaseTimeOutputSet_eq_univ_of_topEdgesIntegrated
      hintegrated zFixed]

/-- Fullness is a sufficient special case of exact mass preservation. -/
theorem definition73CompatibleAtomPhaseTimeKernel_apply_univ_eq_raw_of_full
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
        state Set.univ =
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed
        state Set.univ :=
  presentation.definition73CompatibleAtomPhaseTimeKernel_apply_univ_eq_raw_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) epsilon zFixed state

/-- Conjugating the raw kernel by the explicit ambient-to-compatible
measurable equivalence yields the compatibility kernel exactly. -/
theorem definition73RawFixedAtomPhaseTimeKernel_map_equiv_eq_compatible_of_topEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed).map
        (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
          hintegrated zFixed) =
      presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed := by
  rw [← presentation.definition73CompatibleAtomPhaseTimeKernel_map_val_eq_raw_of_topEdgesIntegrated
    hintegrated epsilon zFixed,
    ← Kernel.map_comp_right _ measurable_subtype_coe
      (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
        hintegrated zFixed).measurable]
  have hcomposition :
      (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
          hintegrated zFixed :
        Definition73LocalPhaseTimeOutput d →
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) ∘
          Subtype.val = id := by
    funext output
    exact Subtype.ext rfl
  rw [hcomposition, Kernel.map_id]

/-- Fullness gives the same exact measurable conjugacy. -/
theorem definition73RawFixedAtomPhaseTimeKernel_map_equiv_eq_compatible_of_full
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed).map
        (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
          (presentation.topEdgesIntegrated_of_full hfull) zFixed) =
      presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed :=
  presentation.definition73RawFixedAtomPhaseTimeKernel_map_equiv_eq_compatible_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) epsilon zFixed

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
