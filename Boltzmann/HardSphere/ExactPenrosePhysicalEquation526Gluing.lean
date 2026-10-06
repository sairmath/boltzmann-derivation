module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Unrooting
public import Boltzmann.Molecule.DisjointUnion

/-!
# Canonical gluing candidate for physical equation (5.26)

The retained and discarded coordinates of a physical equation-(5.26) pair
have disjoint physical labels and the same single physical layer.  Canonically
unrooting the printed retained coordinate therefore permits an actual
finite-carrier disjoint union with the discarded C-molecule.  This file
constructs that well-formed labeled molecule and proves its exact carrier,
layer, label-set, and initial-link laws.

The glued molecule is only a reconstruction candidate.  No theorem here
asserts that it is produced from a bounded full C-molecule by the selected
forest and a certified O-creation trace.  Consequently this construction
alone proves neither pair coverage nor reverse split faithfulness.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation526PhysicalPairRepresentative

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- The canonically unrooted retained coordinate and the discarded coordinate
have identical one-layer bounds. -/
theorem retainedBeforeExternalReroot_bounds_eq_discarded
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retainedBeforeExternalReroot.data.layers.bounds =
      pair.discarded.data.layers.bounds := by
  have hretained := pair.retainedBeforeExternalReroot_isSingleLayerAt
  have hdiscarded := pair.discarded_singleLayer
  cases hretainedBounds :
      pair.retainedBeforeExternalReroot.data.layers.bounds with
  | mk retainedLo retainedHi retainedNonempty =>
      cases hdiscardedBounds : pair.discarded.data.layers.bounds with
      | mk discardedLo discardedHi discardedNonempty =>
          simp only [Definition57IsSingleLayerAt, hretainedBounds,
            hdiscardedBounds] at hretained hdiscarded
          obtain ⟨rfl, rfl⟩ := hretained
          obtain ⟨rfl, rfl⟩ := hdiscarded
          rfl

/-- The actual well-formed finite-carrier gluing candidate obtained by taking
the disjoint union of the canonically unrooted retained coordinate and the
discarded coordinate. -/
abbrev gluedCandidate
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) : LabeledMolecule :=
  LabeledMolecule.disjointUnion
    pair.retainedBeforeExternalReroot pair.discarded
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded

/-- The glued candidate has exactly the complete printed ambient label set. -/
@[simp]
theorem gluedCandidate_labelSet
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.labels.labelSet = Finset.Icc 1 N := by
  rw [gluedCandidate, LabeledMolecule.disjointUnion_labelSet]
  exact pair.retainedBeforeExternalReroot_labels_union_discarded

/-- The left line injection preserves the retained physical label exactly. -/
@[simp]
theorem gluedCandidate_label_inl
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (line : pair.retainedBeforeExternalReroot.data.incidence.Line) :
    pair.gluedCandidate.labels
        (RawIncidence.inlLine
          pair.retainedBeforeExternalReroot.data.incidence
          pair.discarded.data.incidence line) =
      pair.retainedBeforeExternalReroot.labels line :=
  LabeledMolecule.disjointUnion_label_inl
    pair.retainedBeforeExternalReroot pair.discarded
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded line

/-- The right line injection preserves the discarded physical label exactly. -/
@[simp]
theorem gluedCandidate_label_inr
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (line : pair.discarded.data.incidence.Line) :
    pair.gluedCandidate.labels
        (RawIncidence.inrLine
          pair.retainedBeforeExternalReroot.data.incidence
          pair.discarded.data.incidence line) =
      pair.discarded.labels line :=
  LabeledMolecule.disjointUnion_label_inr
    pair.retainedBeforeExternalReroot pair.discarded
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded line

/-- The exact ambient label interval forces the glued candidate to have
precisely `N` particle lines. -/
@[simp]
theorem gluedCandidate_particleLineNumber
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.particleLineNumber = N := by
  calc
    pair.gluedCandidate.data.incidence.particleLineNumber =
        pair.gluedCandidate.labels.labelSet.card :=
      (LineLabeling.card_labelSet pair.gluedCandidate.labels).symm
    _ = (Finset.Icc 1 N).card := by rw [pair.gluedCandidate_labelSet]
    _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- The glued candidate remains supported on the unique printed layer. -/
theorem gluedCandidate_isSingleLayerAt
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition57IsSingleLayerAt ell pair.gluedCandidate := by
  change Definition57IsSingleLayerAt ell pair.retainedBeforeExternalReroot
  exact pair.retainedBeforeExternalReroot_isSingleLayerAt

/-- No initial link is introduced by gluing the two no-link coordinates. -/
@[simp]
theorem gluedCandidate_linkCount_eq_zero
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.linkCount = 0 := by
  change
    pair.retainedBeforeExternalReroot.data.incidence.linkCount +
      pair.discarded.data.incidence.linkCount = 0
  rw [pair.retainedBeforeExternalReroot_linkCount_eq_zero,
    pair.discarded_linkCount_eq_zero]

/-- Atom identities are the exact additive coproduct of the two coordinates. -/
@[simp]
theorem gluedCandidate_atomCount
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.atomCount =
      pair.retainedBeforeExternalReroot.data.incidence.atomCount +
        pair.discarded.data.incidence.atomCount :=
  rfl

/-- Edge identities are the exact additive coproduct of the two coordinates. -/
@[simp]
theorem gluedCandidate_edgeCount
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.edgeCount =
      pair.retainedBeforeExternalReroot.data.incidence.edgeCount +
        pair.discarded.data.incidence.edgeCount :=
  rfl

/-- Port identities are the exact additive coproduct of the two coordinates. -/
@[simp]
theorem gluedCandidate_portCount
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.portCount =
      pair.retainedBeforeExternalReroot.data.incidence.portCount +
        pair.discarded.data.incidence.portCount :=
  rfl

/-- Particle-line identities are the exact additive coproduct of the two
coordinates. -/
@[simp]
theorem gluedCandidate_lineCount
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.gluedCandidate.data.incidence.lineCount =
      pair.retainedBeforeExternalReroot.data.incidence.lineCount +
        pair.discarded.data.incidence.lineCount :=
  rfl

end Definition510Equation526PhysicalPairRepresentative

end

end Boltzmann.HardSphere
