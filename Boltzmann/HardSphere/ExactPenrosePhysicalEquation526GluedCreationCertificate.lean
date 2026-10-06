module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526GluingComponents
public import Boltzmann.HardSphere.RootedPenroseCreationDeletion

/-!
# Explicit creation certificate for the equation-(5.26) glued candidate

The inverse direction of equation (5.26) requires more than the component
decomposition of the canonical glued molecule.  One must delete all of its
O-atoms to a bounded full physical C-molecule, reverse those deletions in a
chronological order, and identify every selected pair of current edges with
the two base edges of the scheduled possible overlap.

This file isolates that exact remaining construction.  First, an arbitrary
certified all-O deletion is reversed into a label-preserving O-creation chain
whenever its cumulative particle-line equivalence preserves the displayed
labels.  The final certificate then separates the following data:

* a bounded full physical C-molecule;
* a Penrose selection forest and a chronological schedule;
* the complete reverse O-surgery sequence from the glued target to the base;
* exact physical-label compatibility; and
* the per-step ancestry equations tagging that reversed sequence by the
  scheduled possible overlaps.

These fields construct a genuine `Definition510CreationTrace`, hence the
existing equation-(5.25) created predicate.  No existence of any field is
asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem labeledMolecule_eq_of_data_eq_labels_heq
    {first second : LabeledMolecule}
    (data_eq : first.data = second.data)
    (labels_eq : HEq first.labels second.labels) : first = second := by
  cases first with
  | mk firstData firstWellFormed firstLabels =>
      cases second with
      | mk secondData secondWellFormed secondLabels =>
          cases data_eq
          have hlabels : firstLabels = secondLabels := eq_of_heq labels_eq
          cases hlabels
          rfl

namespace AllODeletion

/-! ## Reversing a complete O-deletion -/

/-- Pull a terminal particle-line labeling back to the source of a complete
O-deletion along its exact cumulative line equivalence. -/
def pullbackLineLabeling {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ) :
    LineLabeling source.incidence ℕ where
  toEmbedding := deletion.lineEquiv.toEmbedding.trans
    terminalLabels.toEmbedding

@[simp]
theorem pullbackLineLabeling_apply {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ)
    (line : source.incidence.Line) :
    pullbackLineLabeling deletion terminalLabels line =
      terminalLabels (deletion.lineEquiv line) :=
  rfl

/-- The source of a complete deletion, labeled by pulling back a fixed
labeling of its terminal C-molecule. -/
def pullbackLabeledSource {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ) :
    LabeledMolecule where
  data := source
  wellFormed := deletion.source_wellFormed
  labels := pullbackLineLabeling deletion terminalLabels

/-- The terminal C-molecule with the labeling used for the pullback
construction. -/
def labeledTerminal {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ) :
    LabeledMolecule where
  data := terminal
  wellFormed := deletion.target_wellFormed
  labels := terminalLabels

/-- Reverse a complete O-deletion into a chain of actual label-preserving
O-creations.  Intermediate labeled molecules are determined canonically by
pulling the fixed terminal labeling back through the remaining deletions.

The creation order is the reverse of the deletion order: the final deletion
step is created first and the first deletion step is created last. -/
def reverseLabeledCreationChain {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ) :
    LabeledOCreationChain
      (labeledTerminal deletion terminalLabels)
      (pullbackLabeledSource deletion terminalLabels) := by
  induction deletion with
  | done data wellFormed isCMolecule =>
      exact LabeledOCreationChain.nil
  | @step source middle terminal first rest ih =>
      let created : LabeledOCreation
          (pullbackLabeledSource rest terminalLabels)
          (pullbackLabeledSource (AllODeletion.step first rest)
            terminalLabels) :=
        { creation := first
          labels_eq := by
            apply LineLabeling.ext
            intro line
            rfl }
      exact (ih terminalLabels).snoc created

/-- Reversing a complete deletion and then applying the existing
creation-chain-to-deletion construction recovers the literal deletion
sequence.  Thus the reversal changes neither a local surgery certificate nor
its dependent intermediate carriers. -/
@[simp]
theorem reverseLabeledCreationChain_toAllODeletion
    {source terminal : MoleculeData}
    (deletion : AllODeletion source terminal)
    (terminalLabels : LineLabeling terminal.incidence ℕ) :
    (reverseLabeledCreationChain deletion terminalLabels).toAllODeletion
        deletion.target_isCMolecule = deletion := by
  induction deletion with
  | done data wellFormed isCMolecule => rfl
  | @step source middle terminal first rest ih =>
      change AllODeletion.step first
          ((reverseLabeledCreationChain rest terminalLabels).toAllODeletion
            rest.target_isCMolecule) =
        AllODeletion.step first rest
      rw [ih terminalLabels]
      rfl

/-- The reversed chain starts at the literal terminal labeled molecule and
ends at the literal source labeled molecule when the cumulative deletion map
preserves their labels. -/
def reverseLabeledCreationChainOfLabelCompatibility
    {source terminal : LabeledMolecule}
    (deletion : AllODeletion source.data terminal.data)
    (label_map : ∀ line : source.data.incidence.Line,
      source.labels line = terminal.labels (deletion.lineEquiv line)) :
    LabeledOCreationChain terminal source := by
  let canonical := reverseLabeledCreationChain deletion terminal.labels
  have hterminal : labeledTerminal deletion terminal.labels = terminal := by
    apply labeledMolecule_eq_of_data_eq_labels_heq rfl
    exact HEq.rfl
  have hsource : pullbackLabeledSource deletion terminal.labels = source := by
    apply labeledMolecule_eq_of_data_eq_labels_heq
      (first := pullbackLabeledSource deletion terminal.labels)
      (second := source) rfl
    apply heq_of_eq
    apply LineLabeling.ext
    intro line
    exact (label_map line).symm
  rw [hterminal, hsource] at canonical
  exact canonical

end AllODeletion

end

end Boltzmann.HardSphere

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The exact remaining certificate -/

/-- Explicit constructive data sufficient to realize the canonical glued
candidate as an equation-(5.25) target.

`deletion` contains every local four-edge O-surgery certificate.
`label_map` states that its cumulative line equivalence preserves the
physical labels.  `tagged` is the independent chronological/ancestry layer:
it identifies the reversed creation steps with the selected possible
overlaps in `schedule`, including both exact base-edge equations at every
step.  The subtype `forest` separately certifies that the overlap set is an
actual output of the paper's Case-1/Case-2 Penrose selection algorithm. -/
structure Definition510GluedCandidateCreationCertificate
    {N ell s : ℕ} (parameters : Definition57Parameters)
    (s_le_N : s ≤ N)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) where
  base : Definition510Equation525PhysicalBase N ell parameters
  forest : Definition510SelectionForest
    (definition510Equation525PhysicalUnderlyingBase base)
    s_le_N parameters.Lambda
  schedule : Definition510OverlapSchedule
    (definition510Equation525PhysicalUnderlyingBase base) forest.1
  deletion : AllODeletion pair.gluedCandidate.data
    (definition510Equation525PhysicalUnderlyingBase base).1.data
  label_map : ∀ line : pair.gluedCandidate.data.incidence.Line,
    pair.gluedCandidate.labels line =
      definition510BaseLineLabeling
        (definition510Equation525PhysicalUnderlyingBase base)
        (deletion.lineEquiv line)
  tagged : Definition510TaggedCreationChain
    (definition510Equation525PhysicalUnderlyingBase base)
    (Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChainOfLabelCompatibility
      deletion label_map)
    schedule.orderedOverlaps

namespace Definition510GluedCandidateCreationCertificate

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}
  {pair : Definition510Equation526PhysicalPairRepresentative
    N ell s parameters}

/-- The certified all-O deletion, together with exact label compatibility,
canonically supplies the underlying labeled O-creation chain. -/
def creationChain
    (certificate : Definition510GluedCandidateCreationCertificate
      parameters s_le_N pair) :
    LabeledOCreationChain
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase certificate.base))
      pair.gluedCandidate :=
  Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChainOfLabelCompatibility
    certificate.deletion certificate.label_map

/-- Assemble the reversed local surgeries and their schedule ancestry into
the genuine Proposition-5.10 creation trace expected by all downstream
equation-(5.25) and equation-(5.26) APIs. -/
def creationTrace
    (certificate : Definition510GluedCandidateCreationCertificate
      parameters s_le_N pair) :
    Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase certificate.base)
      certificate.forest.1 certificate.schedule pair.gluedCandidate where
  chain := certificate.creationChain
  tagged := certificate.tagged

/-- An explicit glued-candidate construction certificate proves literal
membership in the physical equation-(5.25) created carrier. -/
theorem physicalCreatedPredicate
    (certificate : Definition510GluedCandidateCreationCertificate
      parameters s_le_N pair) :
    Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N pair.gluedCandidate := by
  exact ⟨certificate.base, certificate.forest, certificate.schedule,
    ⟨certificate.creationTrace⟩⟩

/-- Consequently, the existing exact component-recovery theorem places the
printed pair class in the realized range of the total physical
equation-(5.26) forward map.  Trace existence is supplied only by the
explicit certificate above. -/
theorem physicalPairClass_mem_forwardRange
    (certificate : Definition510GluedCandidateCreationCertificate
      parameters s_le_N pair)
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    definition510Equation526PhysicalPairClass pair ∈
      Set.range (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda) :=
  pair.physicalPairClass_mem_forwardRange_of_gluedCandidate_created
    s_le_N two_le_Lambda certificate.physicalCreatedPredicate

end Definition510GluedCandidateCreationCertificate

end

end Boltzmann.HardSphere
