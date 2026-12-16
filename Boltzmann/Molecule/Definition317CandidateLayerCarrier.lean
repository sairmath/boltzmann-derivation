module

public import Boltzmann.Molecule.Definition317RelativeAllLineCut
public import Boltzmann.Molecule.Definition317CandidateAllLineLayers

/-!
# Exact original particle support of a candidate layer

The exact original atom-layer reader identifies a further candidate layer
cut with the intersection of the SAME completed ambient subset and the
original physical layer. Every line meeting such an atom therefore occurs
in that original ambient layer by its original lifespan certificate.

Consequently a candidate line outside the original layer carrier has no
atom in this candidate layer. Only these spectators may be removed when
forming the local candidate. Original occurring empty lines are retained;
no candidate/ambient lifespan equality or atom-identity claim is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)
  (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)

include aligned

/-- A further candidate layer selects exactly the original completed atoms
of the corresponding physical layer, with the original ambient identities. -/
theorem cutAtoms_at_layer_eq_inter :
    relative.submoleculeRealization.cutAtoms (candidate.data.layers.atomsAt layer) =
      completed ∩ ambient.layers.atomsAt originalLayer := by
  ext atom
  constructor
  · intro member
    have retained := relative.submoleculeRealization.cutAtoms_subset
      (candidate.data.layers.atomsAt layer) member
    have localMember := (relative.submoleculeRealization.mem_cutAtoms_iff
      (candidate.data.layers.atomsAt layer) ⟨atom, retained⟩).mp member
    have atLayer := (candidate.data.layers.mem_atomsAt layer _).mp localMember
    have exactLayer := relative.atomLayer_map ⟨atom, retained⟩
    have lower := (ambient.layers.atomLayer atom).lower_le
    have originalLower := originalLayer.lower_le
    rw [atLayer] at exactLayer
    change layer.1 = (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 at exactLayer
    have same : ambient.layers.atomLayer atom = originalLayer := by
      apply Subtype.ext
      omega
    exact Finset.mem_inter.mpr ⟨retained, (ambient.layers.mem_atomsAt originalLayer atom).mpr same⟩
  · intro member
    obtain ⟨retained, atLayer⟩ := Finset.mem_inter.mp member
    apply (relative.submoleculeRealization.mem_cutAtoms_iff
      (candidate.data.layers.atomsAt layer) ⟨atom, retained⟩).mpr
    apply (candidate.data.layers.mem_atomsAt layer _).mpr
    apply Subtype.ext
    have exactLayer := relative.atomLayer_map ⟨atom, retained⟩
    rw [(ambient.layers.mem_atomsAt originalLayer atom).mp atLayer] at exactLayer
    exact exactLayer.trans aligned.symm

/-- Every atom-bearing line of the candidate layer belongs to the original
ambient layer's physical particle carrier, using the original lifespans. -/
theorem layer_intersects_implies_original_line_occurs
    (line : candidate.data.incidence.Line)
    (intersects : candidate.data.incidence.LineIntersectsAtomSet
      (candidate.data.layers.atomsAt layer) line) :
    relative.lineRealization.lineEquiv line ∈ ambient.layers.linesOccurringAt originalLayer := by
  obtain ⟨atom, selected, onLine⟩ :=
    (relative.cut_line_intersects_iff (candidate.data.layers.atomsAt layer) line).mp intersects
  rw [relative.cutAtoms_at_layer_eq_inter layer originalLayer aligned] at selected
  have inLayer := (ambient.layers.mem_atomsAt originalLayer atom).mp
    (Finset.mem_inter.mp selected).2
  have lifespan := relative.submoleculeRealization.ambientWellFormed.atomsWithinLifespans onLine
  rw [inLayer] at lifespan
  exact (ambient.layers.mem_linesOccurringAt originalLayer _).mpr lifespan

/-- An original particle not occurring in the selected source layer is
proved to be an atom-free spectator in the candidate cut. -/
theorem outside_original_layer_has_no_candidate_layer_atom
    (line : candidate.data.incidence.Line)
    (outside : relative.lineRealization.lineEquiv line ∉
      ambient.layers.linesOccurringAt originalLayer) :
    ¬ candidate.data.incidence.LineIntersectsAtomSet (candidate.data.layers.atomsAt layer) line := by
  intro intersects
  exact outside (relative.layer_intersects_implies_original_line_occurs
    layer originalLayer aligned line intersects)

/-- Every actual layer port has an original owner in the source carrier.
This applies unchanged after the auxiliary all-line lifespan completion. -/
theorem layerPort_original_owner_occurs (port : candidate.data.LayerPort layer) :
    relative.lineRealization.lineEquiv
        (candidate.data.incidence.lineOfEdge (candidate.data.incidence.portEdge port.1)) ∈
      ambient.layers.linesOccurringAt originalLayer := by
  apply relative.layer_intersects_implies_original_line_occurs layer originalLayer aligned
  exact ⟨candidate.data.incidence.portAtom port.1,
    (candidate.data.layers.mem_atomsAt layer _).mpr port.2, port.1, rfl, rfl⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
