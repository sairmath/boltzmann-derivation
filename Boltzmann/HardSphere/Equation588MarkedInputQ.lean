module

public import Boltzmann.Molecule.AssociatedInputQNaturality
public import Boltzmann.HardSphere.Equation588CandidateLayerCutMarkedMoleculeRecovery

/-!
# Actual associated-input recovery for an equation-(5.88) marked cut

Source: locked arXiv:2408.07818v3, complete printed pages 25--27,
32--34, 57--59 and 67--68. The exact marked decoder restores the fixed
endpoints that an ordinary layer cut would otherwise make free.

This theorem applies the proved finite-input covariance to the ACTUAL
restored-molecule isomorphism, not a supplied structural or weight map.
The source's positive lowest layer is derived from the selected piece's
actual single-layer certificate and its positive finite layer index.
Both normalized charts are canonical, so the existing compatibility
theorem needs no physical inherited-label kernel.

The same tau, epsilon and fA are retained, and the initial-link boundary
choice is transported through the actual inverse link equivalence. Both
the complete signed input Q and its literal absolute value are recovered.
The retained fixed marks are not discarded. No dynamics, support identity,
integrability, full associated-integral covariance or weighted (5.88)
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The actual marked layer-cut decoder has exactly the selected piece's
complete finite input factors, signed and absolute, in canonical charts. -/
theorem equation588CandidateLayerCutRestored_associatedInputQ_and_absolute_eq
    {d : ℕ} {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (equation588CandidateLayerCutRestoredMoleculeData sequence piece).incidence.Link →
      InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (sequence.pieces piece).1.data.incidence.lineCount) :
    let iso := equation588CandidateLayerCutRestoredMoleculeDataIso sequence piece
    let hLo : 1 ≤ (equation588CandidateLayerCutRestoredMoleculeData sequence piece).layers.bounds.ellLo := by
      rw [iso.ellLo_eq, (equation588Piece_singleLayerAt sequence piece).1]
      exact (Finset.mem_Icc.mp piece.2).1
    let sourceLabels := MoleculeDataIso.canonicalNormalizedLineLabeling
      (equation588CandidateLayerCutRestoredMoleculeData sequence piece)
    let targetLabels := MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data
    let sourceLinks := AdmissibleInitialLinkFactor.ofBoundary
      (equation588CandidateLayerCutRestoredMoleculeData_wellFormed sequence piece)
      sourceLabels epsilon boundary
    let targetLinks := AdmissibleInitialLinkFactor.ofBoundary (sequence.pieces piece).1.wellFormed
      targetLabels epsilon (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link))
    associatedInputQ hLo sourceLabels tau fA sourceLinks (iso.configurationEquiv d z) =
        associatedInputQ (iso.ellLo_eq ▸ hLo) targetLabels tau fA targetLinks z ∧
      absoluteAssociatedInputQ hLo sourceLabels tau fA sourceLinks (iso.configurationEquiv d z) =
        absoluteAssociatedInputQ (iso.ellLo_eq ▸ hLo) targetLabels tau fA targetLinks z := by
  let iso := equation588CandidateLayerCutRestoredMoleculeDataIso sequence piece
  have hLo : 1 ≤ (equation588CandidateLayerCutRestoredMoleculeData sequence piece).layers.bounds.ellLo := by
    rw [iso.ellLo_eq, (equation588Piece_singleLayerAt sequence piece).1]
    exact (Finset.mem_Icc.mp piece.2).1
  exact ⟨iso.associatedInputQ_ofBoundary_comp_configurationEquiv
      (equation588CandidateLayerCutRestoredMoleculeData_wellFormed sequence piece)
      (sequence.pieces piece).1.wellFormed hLo
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)
      iso.normalizedLineLabelingCompatible_canonical tau epsilon fA boundary z,
    iso.absoluteAssociatedInputQ_ofBoundary_comp_configurationEquiv
      (equation588CandidateLayerCutRestoredMoleculeData_wellFormed sequence piece)
      (sequence.pieces piece).1.wellFormed hLo
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)
      iso.normalizedLineLabelingCompatible_canonical tau epsilon fA boundary z⟩

end

end Boltzmann.HardSphere
