module

public import Boltzmann.Molecule.Definition814OriginalVectorMeasure
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor

/-!
# Original-to-whole-cut ordered local factors

The actual general-cut incidence retains the same original four ports at
each atom. Their ORIGINAL serial pairing is preserved by original-line
readers followed by genuine serial-component relining. This constructs
the target presentation in the same order; no branch-alignment premise or
permutation-invariance hypothesis on profiles is used.

For EVERY original phase assignment on the original affected-bond
diagonals and EVERY signed atom-clock tuple, the actual cut phase reader
preserves both ordered phase pairs, the complete printed residual (including
the C-position shear), incoming flux and arbitrary atom-indexed profile
products. The pointwise implication is retained explicitly. Its separate
AE corollary is ONLY for the original vector-only chain measure constructed
in C560, not for a subsequently imposed singular contact/radial measure.
No null-set restriction or full singular-operator identity is asserted.
The literal lowest-C printed bottom-edge prescription remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutOriginalFactors

open MeasureTheory GeneralCutRaw GeneralCutLinePath GeneralCutPhaseReader
open OriginalVectorMeasure
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The actual same-port serial branch is preserved AND reflected after
relines are constructed. This is local seriality, not equality of all old
and new line carriers or an incidence/phase-label commuting square. -/
theorem generalCut_definition73SerialPairAt_iff
    (atom : M.Atom) (bottom top : M.Port) :
    (generalCutIncidence hpath hacyclic selection).Definition73SerialPairAt atom bottom top ↔
      M.Definition73SerialPairAt atom bottom top := by
  constructor
  · intro paired
    have bottomData := (M.mem_bottomPortsAt atom bottom).mp paired.1
    have topData := (M.mem_topPortsAt atom top).mp paired.2.1
    have rawSerial : (generalCutRaw hpath hacyclic selection).SerialAt atom
        ((generalCutRaw hpath hacyclic selection).portEdge bottom)
        ((generalCutRaw hpath hacyclic selection).portEdge top) := by
      apply ((generalCutRaw hpath hacyclic selection).toyCutReline_serialAt _ _ _).mp
      refine ⟨?_, ?_, paired.2.2⟩
      · exact ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨bottom, bottomData.1, bottomData.2, rfl⟩
      · exact ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨top, topData.1, topData.2, rfl⟩
    refine ⟨paired.1, paired.2.1, ?_⟩
    exact (generalCutRaw_port_oldLine hpath hacyclic selection bottom).symm.trans
      (rawSerial.2.2.trans (generalCutRaw_port_oldLine hpath hacyclic selection top))
  · intro paired
    have bottomData := (M.mem_bottomPortsAt atom bottom).mp paired.1
    have topData := (M.mem_topPortsAt atom top).mp paired.2.1
    have rawSerial : (generalCutRaw hpath hacyclic selection).SerialAt atom
        ((generalCutRaw hpath hacyclic selection).portEdge bottom)
        ((generalCutRaw hpath hacyclic selection).portEdge top) := by
      refine ⟨?_, ?_, ?_⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨bottom, bottomData.1, bottomData.2, rfl⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨top, topData.1, topData.2, rfl⟩
      · rw [generalCutRaw_port_oldLine, generalCutRaw_port_oldLine]
        exact paired.2.2
    have relined := ((generalCutRaw hpath hacyclic selection).toyCutReline_serialAt _ _ _).mpr rawSerial
    exact ⟨paired.1, paired.2.1, relined.2.2⟩

/-- A genuine target presentation retaining the same four original ports
in the same order, with its actual relined seriality proved above. -/
def generalCutOriginalBranchPresentation {atom : M.Atom}
    (original : M.Definition73AtomBranchPresentation atom) :
    (generalCutIncidence hpath hacyclic selection).Definition73AtomBranchPresentation atom where
  bottomFirst := original.bottomFirst
  bottomSecond := original.bottomSecond
  topFirst := original.topFirst
  topSecond := original.topSecond
  bottomFirst_mem := original.bottomFirst_mem
  bottomSecond_mem := original.bottomSecond_mem
  topFirst_mem := original.topFirst_mem
  topSecond_mem := original.topSecond_mem
  bottomFirst_ne_second := original.bottomFirst_ne_second
  topFirst_ne_second := original.topFirst_ne_second
  first_serial := (generalCut_definition73SerialPairAt_iff hpath hacyclic selection atom
    original.bottomFirst original.topFirst).mpr original.first_serial
  second_serial := (generalCut_definition73SerialPairAt_iff hpath hacyclic selection atom
    original.bottomSecond original.topSecond).mpr original.second_serial
  bottom_exhaustive := original.bottom_exhaustive
  top_exhaustive := original.top_exhaustive

/-- Exact original branch order, without even a simultaneous swap. -/
theorem generalCutOriginalBranchPresentation_ports {atom : M.Atom}
    (original : M.Definition73AtomBranchPresentation atom) :
    (generalCutOriginalBranchPresentation hpath hacyclic selection original).bottomFirst =
        original.bottomFirst ∧
      (generalCutOriginalBranchPresentation hpath hacyclic selection original).bottomSecond =
        original.bottomSecond ∧
      (generalCutOriginalBranchPresentation hpath hacyclic selection original).topFirst =
        original.topFirst ∧
      (generalCutOriginalBranchPresentation hpath hacyclic selection original).topSecond =
        original.topSecond := ⟨rfl, rfl, rfl, rfl⟩

/-- Apply the literal same-port construction at each same original atom. -/
def generalCutOriginalBranchPresentationFamily
    (original : M.Definition73AtomBranchPresentationFamily) :
    (generalCutIncidence hpath hacyclic selection).Definition73AtomBranchPresentationFamily :=
  fun atom => generalCutOriginalBranchPresentation hpath hacyclic selection (original atom)

/-- Original signed times are retained, while phases use the independently
proved whole-cut star/fixed phase reader. -/
def generalCutOriginalState {d : ℕ}
    (original : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d (generalCutIncidence hpath hacyclic selection) :=
  (generalCutPhaseReader hpath hacyclic selection d original.1, original.2)

theorem generalCutOriginalState_time {d : ℕ}
    (original : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
    (generalCutOriginalState hpath hacyclic selection original).2 atom = original.2 atom := rfl

/-- Both ordered phase pairs agree at each literal original atom on the
original affected-bond diagonals. No contact restriction is being applied. -/
theorem generalCutOriginalBranchPresentation_phasePairs {d : ℕ} {atom : M.Atom}
    (original : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d phases) :
    (generalCutOriginalBranchPresentation hpath hacyclic selection original).incomingPhasePair
        (generalCutPhaseReader hpath hacyclic selection d phases) =
      original.incomingPhasePair phases ∧
    (generalCutOriginalBranchPresentation hpath hacyclic selection original).outgoingPhasePair
        (generalCutPhaseReader hpath hacyclic selection d phases) =
      original.outgoingPhasePair phases := by
  constructor
  · exact Prod.ext
      (generalCutPhaseReader_port hpath hacyclic selection d phases diagonal original.bottomFirst)
      (generalCutPhaseReader_port hpath hacyclic selection d phases diagonal original.bottomSecond)
  · exact Prod.ext
      (generalCutPhaseReader_port hpath hacyclic selection d phases diagonal original.topFirst)
      (generalCutPhaseReader_port hpath hacyclic selection d phases diagonal original.topSecond)

/-- Full original-to-whole-cut residual identity, including both the
atom-kind-dependent vector residual and the literal radius-minus-epsilon
scalar. Arbitrary signed clocks and arbitrary real epsilon are retained. -/
theorem generalCutOriginal_literalPrintedResidual {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d state.1) (atom : M.Atom) :
    definition73AllEdgeLiteralPrintedResidual
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original) epsilon
        (generalCutOriginalState hpath hacyclic selection state) atom =
      definition73AllEdgeLiteralPrintedResidual original epsilon state atom := by
  have phases := generalCutOriginalBranchPresentation_phasePairs
    hpath hacyclic selection (original atom) state.1 diagonal
  simp only [definition73AllEdgeLiteralPrintedResidual, generalCutOriginalBranchPresentationFamily,
    generalCutOriginalState]
  rw [phases.1, phases.2]
  rfl

/-- Preserve the printed negative-part incoming flux itself, with no
on-contact radial-flux replacement and no assumed branch symmetry. -/
theorem generalCutOriginal_incomingFlux {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d state.1) (atom : M.Atom) :
    definition73IncomingFlux epsilon
        ((generalCutOriginalState hpath hacyclic selection state).2 atom,
          (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original atom).incomingPhasePair
            (generalCutOriginalState hpath hacyclic selection state).1) =
      definition73IncomingFlux epsilon (state.2 atom, (original atom).incomingPhasePair state.1) := by
  have phases := generalCutOriginalBranchPresentation_phasePairs
    hpath hacyclic selection (original atom) state.1 diagonal
  change definition73IncomingFlux epsilon
    (state.2 atom, (generalCutOriginalBranchPresentation hpath hacyclic selection
      (original atom)).incomingPhasePair (generalCutPhaseReader hpath hacyclic selection d state.1)) = _
  rw [phases.1]

/-- The finite printed-flux product contains exactly the SAME original
atom factors, proved pointwise first and only then multiplied. -/
theorem generalCutOriginal_printedFluxProduct {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d state.1) :
    definition73AllEdgePrintedFluxProduct
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original) epsilon
        (generalCutOriginalState hpath hacyclic selection state) =
      definition73AllEdgePrintedFluxProduct original epsilon state := by
  unfold definition73AllEdgePrintedFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  exact generalCutOriginal_incomingFlux hpath hacyclic selection original epsilon state diagonal atom

/-- Arbitrary original atom-indexed local profiles retain their exact
ordered arguments. No permutation-invariance assumption or factorization
of an arbitrary global Q is used. -/
theorem generalCutOriginal_profileFluxProduct {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d state.1) :
    definition73AllEdgeProfileFluxProduct
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original) epsilon profiles
        (generalCutOriginalState hpath hacyclic selection state) =
      definition73AllEdgeProfileFluxProduct original epsilon profiles state := by
  unfold definition73AllEdgeProfileFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  rw [generalCutOriginal_literalPrintedResidual hpath hacyclic selection original epsilon state diagonal,
    generalCutOriginal_incomingFlux hpath hacyclic selection original epsilon state diagonal]

/-- One VECTOR-ONLY full-measure set supplies both ordered phase-pair
identities at all atoms. This is not an assertion about a new singular
measure obtained by imposing contact constraints. -/
theorem generalCutOriginal_phasePairs_ae {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ phases ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ atom : M.Atom,
        (generalCutOriginalBranchPresentation hpath hacyclic selection (original atom)).incomingPhasePair
            (generalCutPhaseReader hpath hacyclic selection d phases) =
          (original atom).incomingPhasePair phases ∧
        (generalCutOriginalBranchPresentation hpath hacyclic selection (original atom)).outgoingPhasePair
            (generalCutPhaseReader hpath hacyclic selection d phases) =
          (original atom).outgoingPhasePair phases := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with phases diagonal
  intro atom
  exact generalCutOriginalBranchPresentation_phasePairs
    hpath hacyclic selection (original atom) phases diagonal

/-- The same VECTOR-ONLY full-measure set preserves full printed residuals
for every signed clock tuple simultaneously. The pointwise theorem above
is the dependency for any later genuine singular-kernel support proof. -/
theorem generalCutOriginal_literalPrintedResidual_ae {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ phases ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ clocks : Definition73RealAtomTimes M, ∀ atom : M.Atom,
        definition73AllEdgeLiteralPrintedResidual
            (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original) epsilon
            (generalCutOriginalState hpath hacyclic selection (phases, clocks)) atom =
          definition73AllEdgeLiteralPrintedResidual original epsilon (phases, clocks) atom := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with phases diagonal
  intro clocks atom
  exact generalCutOriginal_literalPrintedResidual
    hpath hacyclic selection original epsilon (phases, clocks) diagonal atom

/-- Arbitrary local profiles and all signed clocks are preserved under
the explicitly constructed vector-only measure. No AE equality is being
restricted to a new singular contact/radial constraint. -/
theorem generalCutOriginal_profileFluxProduct_ae {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ phases ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ clocks : Definition73RealAtomTimes M,
        definition73AllEdgeProfileFluxProduct
            (generalCutOriginalBranchPresentationFamily hpath hacyclic selection original) epsilon profiles
            (generalCutOriginalState hpath hacyclic selection (phases, clocks)) =
          definition73AllEdgeProfileFluxProduct original epsilon profiles (phases, clocks) := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with phases diagonal
  intro clocks
  exact generalCutOriginal_profileFluxProduct
    hpath hacyclic selection original epsilon profiles (phases, clocks) diagonal

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutOriginalFactors
