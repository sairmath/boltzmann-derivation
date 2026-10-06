module

public import Boltzmann.HardSphere.Definition57ExactRegularParticleBound
public import Boltzmann.HardSphere.Equation588CandidateExactRootFiber

/-!
# All candidate root caps from the outer terminal cap

Source: the exact parameter recurrence (1.32), printed page 14;
Proposition 5.16 and its source particle count, printed pages 49--51;
and equations (5.86)--(5.88), printed pages 57--58, of the locked v3 paper.

The literal previous root set is a subset of the complete source line-label
set. The proved strict source particle bound and the exact scale recurrence
therefore propagate a cap backward, including layer zero. The dimension-zero
case is handled by Lambda = 1 and the strict bound, not by a new hypothesis.
The full root-cap family is equivalent to the terminal |H| <= A_ell, which
the literal outer PaperLabelSubset domain supplies.

Under exact pregluing and the still-explicit inherited-label kernel,
complete candidate representative membership is equivalent to that terminal
cap and the first-piece bottom initial-link forest. Those certificates
construct the exact root-fiber member. No arbitrary source forest, label
kernel, quotient coherence, reverse coverage, or equation-(5.88) identity is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The exact hierarchy absorbs the strict source particle cap.  No
positive-dimension hypothesis is added: dimension zero forces `Lambda = 1`
and the strict component bound forces a zero particle cap. -/
theorem equation587Parameter_strictParticleCap_le_previous
    (parameters : Proposition325Parameters)
    (k : PositiveCumulantLayerIndex parameters.L) :
    parameters.A k.1 * (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 ≤
      parameters.A (k.1 - 1) := by
  have hk := Finset.mem_Icc.mp k.2
  by_cases hdimension : parameters.scaleDimension = 0
  · simp [parameters.Lambda_eq k.1 hk.2, hdimension]
  have ha : 1 ≤ parameters.A k.1 := parameters.A_positive k.1 hk.2
  have hlambda : 1 ≤ parameters.Lambda k.1 := by
    rw [parameters.Lambda_eq k.1 hk.2]
    exact one_le_pow₀ ha
  have ha_lambda : parameters.A k.1 ≤ parameters.Lambda k.1 := by
    rw [parameters.Lambda_eq k.1 hk.2]
    calc
      parameters.A k.1 = parameters.A k.1 ^ 1 := by simp
      _ ≤ parameters.A k.1 ^ (10 * parameters.scaleDimension) :=
        pow_le_pow_right' ha (by omega)
  calc
    parameters.A k.1 * (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 ≤
        parameters.A k.1 * parameters.Lambda k.1 * parameters.Lambda k.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ ≤ parameters.Lambda k.1 * parameters.Lambda k.1 * parameters.Lambda k.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha_lambda)
    _ = parameters.Lambda k.1 ^ 3 := by ring
    _ ≤ parameters.Lambda k.1 ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (k.1 - 1) :=
      (parameters.A_previous_eq k.1 hk.1 hk.2).symm

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The literal previous root set is bounded using its source subset
inclusion into the full particle-label set, not a quotient normalization. -/
theorem equation587Sequence_previousRootCard_le
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.roots (equation587PreviousRootIndex k)).card ≤
      (sequence.roots (equation587CurrentRootIndex k)).card *
        (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 := by
  calc
    (sequence.roots (equation587PreviousRootIndex k)).card ≤
        (sequence.pieces k).1.labels.labelSet.card :=
      Finset.card_le_card (sequence.previousRoot_subset_labelSet k)
    _ = (sequence.pieces k).1.data.incidence.particleLineNumber :=
      LineLabeling.card_labelSet _
    _ ≤ (sequence.roots (equation587CurrentRootIndex k)).card *
        (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 :=
      definition57ExactFAtRoot_particleLineNumber_le (sequence.pieces k)

/-- A current root cap implies the preceding root cap via the actual
source count and the exact parameter recurrence. -/
theorem equation587Sequence_previousRootCap_of_currentRootCap
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1)
    (hcurrent : (sequence.roots (equation587CurrentRootIndex k)).card ≤
      parameters.A k.1) :
    (sequence.roots (equation587PreviousRootIndex k)).card ≤
      parameters.A (k.1 - 1) := by
  calc
    (sequence.roots (equation587PreviousRootIndex k)).card ≤
        (sequence.roots (equation587CurrentRootIndex k)).card *
          (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 :=
      equation587Sequence_previousRootCard_le sequence k
    _ ≤ parameters.A k.1 * (parameters.Lambda k.1 - 1) * parameters.Lambda k.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcurrent)
    _ ≤ parameters.A (k.1 - 1) :=
      equation587Parameter_strictParticleCap_le_previous parameters
        (equation587AmbientPositiveLayer ell k)

/-- Every literal root cap, including layer zero, follows from the
terminal cap supplied by the outer Proposition-3.25 summation domain.
No independent intermediate cap is assumed. -/
theorem equation587Sequence_allRootCaps_of_terminalCap
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hterminal : H.card ≤ parameters.A ell.1) :
    ∀ k : CumulantLayerIndex ell.1,
      (sequence.roots k).card ≤ parameters.A k.1 := by
  intro k
  have cap : ∀ j (hj : j ≤ ell.1),
      (sequence.roots ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩⟩).card ≤
        parameters.A j := by
    intro j hj
    refine Nat.decreasingInduction
      (motive := fun i hi =>
        (sequence.roots ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩⟩).card ≤
          parameters.A i) ?_ ?_ hj
    · intro i hi hnext
      let piece : PositiveCumulantLayerIndex ell.1 :=
        ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, hi⟩⟩
      have hcurrent : (sequence.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1 := hnext
      have hprevious :=
        equation587Sequence_previousRootCap_of_currentRootCap
          sequence piece hcurrent
      simpa only [piece, equation587PreviousRootIndex, Nat.add_sub_cancel]
        using hprevious
    · change (sequence.roots (equation587TerminalRootIndex ell)).card ≤
        parameters.A ell.1
      rw [sequence.terminalRoot_eq]
      exact hterminal
  exact cap k.1 (Finset.mem_Icc.mp k.2).2

/-- The complete root-cap family has precisely the outer terminal cap as
its remaining source-domain requirement. -/
theorem equation587Sequence_allRootCaps_iff_terminalCap
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∀ k : CumulantLayerIndex ell.1,
      (sequence.roots k).card ≤ parameters.A k.1) ↔
      H.card ≤ parameters.A ell.1 := by
  constructor
  · intro hcaps
    have hterminal := hcaps (equation587TerminalRootIndex ell)
    simpa only [sequence.terminalRoot_eq, equation587TerminalRootIndex_value]
      using hterminal
  · exact equation587Sequence_allRootCaps_of_terminalCap sequence

/-- The literal Proposition-3.25 outer summation domain supplies the
terminal cap and therefore every intermediate cap. -/
theorem equation587Sequence_allRootCaps_of_paperLabelSubset
    {s : ℕ} (rootSubset : PaperLabelSubset s)
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell rootSubset.1)
    (hs : s ≤ parameters.A ell.1) :
    ∀ k : CumulantLayerIndex ell.1,
      (sequence.roots k).card ≤ parameters.A k.1 := by
  apply equation587Sequence_allRootCaps_of_terminalCap sequence
  calc
    rootSubset.1.card ≤ (paperParticleLabelSet s).card :=
      Finset.card_le_card (Finset.mem_powerset.mp rootSubset.2)
    _ = s := by simp [paperParticleLabelSet]
    _ ≤ parameters.A ell.1 := hs

/-- Candidate crossing caps now follow from the outer terminal cap through
the explicit crossing-to-literal-root equivalence. -/
theorem equation588Candidate_allParticleCaps_of_terminalCap
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hterminal : H.card ≤ parameters.A ell.1) :
    ∀ layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      ((equation588CandidateMoleculeData sequence).layers.linesCrossingAt layer).card ≤
        (parameters.fParameters ell).particleCap layer.1 := by
  apply (equation588Candidate_allParticleCaps_iff sequence).mpr
  intro piece
  exact equation587Sequence_allRootCaps_of_terminalCap sequence hterminal
    (equation587CurrentRootIndex piece)

/-- Under the retained exact pregluing and inherited-label-kernel data,
the complete corrected representative predicate has precisely the outer
terminal cap and first-piece initial forest as remaining conditions. -/
theorem equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_firstForest
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
        (equation588CandidateLabeledMolecule
          data.toEquation587ExactRegularRepresentativeSequence hkernel) ↔
      H.card ≤ parameters.A ell.1 ∧
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed := by
  rw [equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_firstForest]
  constructor
  · rintro ⟨hroots, hforest⟩
    refine ⟨?_, hforest⟩
    have hterminal := hroots (equation587TerminalPositiveLayer ell)
    simpa only [equation587CurrentRootIndex_terminal,
      data.terminalRoot_eq, equation587TerminalPositiveLayer_value] using hterminal
  · rintro ⟨hterminal, hforest⟩
    refine ⟨?_, hforest⟩
    intro piece
    exact equation587Sequence_allRootCaps_of_terminalCap
      data.toEquation587ExactRegularRepresentativeSequence hterminal
      (equation587CurrentRootIndex piece)

/-- Insert the candidate into the exact literal root fiber, using only the
outer terminal cap in place of all intermediate source caps.  The initial
forest and inherited-label kernel remain explicit; no quotient coherence,
coverage, injectivity, or sum/integral identity is claimed. -/
def equation588CandidateSourceExactFRootFiberOfTerminalCap
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (hforest :
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  equation588CandidateSourceExactFRootFiber data hkernel
    (fun piece => equation587Sequence_allRootCaps_of_terminalCap
      data.toEquation587ExactRegularRepresentativeSequence hterminal
      (equation587CurrentRootIndex piece)) hforest

end

end Boltzmann.HardSphere
