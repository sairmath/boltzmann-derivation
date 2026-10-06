module

public import Boltzmann.Molecule.Section14CanonicalRetainedTransport
public import Boltzmann.Molecule.Section14InputPointwiseTwist
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor

/-!
# Proposition 14.2: the literal normalized input under representative change

Transport every original bottom factor, the printed plus shift, and the
whole original strict clock domain in (14.1). Combine this equality with
the actual every-fixed retained-source law and original integer epsilon
normalization. The overlap sign is counted on the actual original atoms.
This is an identity for the existing regular integral, not yet its
identification with the prescribed physical IN of (14.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopIsoVolume

noncomputable section

/-- The literal (14.1) input transports through the original all-edge/time
map, with every bottom factor and the complete strict domain retained. -/
theorem MoleculeDataIso.section14InputQ_map {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    target.section14InputQ tau g (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) =
      source.section14InputQ tau g state := by
  unfold MoleculeData.section14InputQ
  rw [iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff]
  split_ifs
  · rw [← iso.ellLo_eq, ← iso.incidenceIso.bottomEndEquiv.prod_comp]
    apply Finset.prod_congr rfl
    intro edge _
    rw [RawIncidenceIso.coe_bottomEndEquiv,
      iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
  · rfl

private theorem overlap_card_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    source.data.incidence.overlapAtoms.card = target.data.incidence.overlapAtoms.card := by
  apply Finset.card_equiv iso.dataIso.incidenceIso.atomEquiv
  intro atom
  simp only [RawIncidence.mem_overlapAtoms, iso.dataIso.incidenceIso.atomKind_map]

/-- Both original scalar factors and the actual regular (14.1) integral
are unchanged under rooted connected representative change, at EVERY
corresponding fixed tuple. No equality of integral values is a premise. -/
theorem LabeledMoleculeIso.section14Canonical_signed_normalized_input_map
    {source target : LabeledMolecule} (iso : LabeledMoleculeIso source target) {d : ℕ}
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (current : source.data.incidence.Atom)
    (sourceNoParent : ∀ parent : source.data.incidence.Atom,
      ¬ source.data.incidence.Parent parent current)
    (targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current))
    (epsilon : ℝ) (fixed : FixedTopPhase d source.data.incidence)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    (-1 : ℝ) ^ source.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d source.data.incidence epsilon *
      (∫ state, source.data.section14InputQ tau g state
        ∂retainedFixedTopKernel (source.section14CanonicalLastSchedule current sourceNoParent)
          source.wellFormed.linePathWellFormed source.section14CanonicalPresentations epsilon fixed) =
    (-1 : ℝ) ^ target.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d target.data.incidence epsilon *
      (∫ state, target.data.section14InputQ tau g state
        ∂retainedFixedTopKernel
          (target.section14CanonicalLastSchedule (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
          target.wellFormed.linePathWellFormed target.section14CanonicalPresentations epsilon
          (fixedPhaseEquiv iso.dataIso.incidenceIso d fixed)) := by
  have transported := iso.section14Canonical_retained_integral root isRoot connected
    current sourceNoParent targetNoParent epsilon fixed (target.data.section14InputQ tau g)
  simp only [iso.dataIso.section14InputQ_map] at transported
  rw [transported, overlap_card_map iso,
    iso.dataIso.incidenceIso.definition73AssociatedEpsilonFactor_eq]

end

end Boltzmann.Molecule
