module

public import Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix

/-!
# Simultaneous actual prefix identities on every earlier-anchored line

One original physical-input conull set precedes all actual C-reductions,
admissible paths, queries, relative candidates and earlier line anchors.
The full terminal-query selected set is literal on each such original line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefixAE
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeAnchoredLinePrefix
open scoped NNReal
noncomputable section

/-- On ONE original physical-input conull set, ALL arbitrary genuine
relative candidates have the literal actual completed set on each original
line containing an atom below their final clipped layer. The equality is
at the full query, not only at the final layer's starting cut. -/
theorem ae_actualReduction_anchored_line_prefix
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient),
              CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed →
              ∀ (line : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom),
                ambient.incidence.AtomOnLine earlyAtom line →
                (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
                  candidate.data.layers.bounds.ellHi →
                completed ∩ ambient.incidence.atomsOnLine line =
                  whole.completedBefore query ∩ ambient.incidence.atomsOnLine line := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative line atom onLine early
  exact retained_line_eq_actual_of_early_atom admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 rfl line atom onLine early

end
end Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefixAE
