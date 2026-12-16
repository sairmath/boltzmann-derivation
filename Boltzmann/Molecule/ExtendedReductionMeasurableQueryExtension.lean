module

public import Boltzmann.Molecule.ActualOpenGapWordRelabeling
public import Boltzmann.Molecule.PhysicalOpenGapWordChoice
public import Boltzmann.Molecule.ExtendedReductionWholeWordRigidityAE

/-!
# A jointly measurable query extension for every supplied actual E-reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The explicit full-line relabeling bridge removes the own-label restriction
from actual whole-word output rigidity. Every label choice preserves the
literal word length, source condition and physical output.

Actual bounded-word coverage then guarantees that the finite prioritized
choice admits a word. Uniform actual rigidity identifies ANY chosen
admitted word with the actual query. Fixing the canonical original-line
labeling yields ONE jointly measurable map of real query and physical
initial configuration agreeing with EVERY supplied actual reduction,
on one initial full-volume set before all queries and certificates.

This is an extension on actual reduction support, not proof that that
support is measurable or exhaustive. No arbitrary selected-history
reduction is constructed. Outside the branch union the extension is only
its declared fallback. Neither original-word disjointness, global physical
flow existence, global volume preservation nor an integral law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Exact relabeling removes the own-label restriction from AE physical
branch rigidity. ALL candidate labels and words follow the same AE set. -/
theorem ae_extendedReduction_allLabels_physicalOpenGapBranch_eq_query
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (labels : NormalizedLineLabeling data.incidence)
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        initial ∈ (definition73PhysicalOpenGapCollisionWordBranch he labels
          r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word).source →
        word.length ≤ data.incidence.atomCount ∧
          definition73PhysicalOpenGapCollisionWordBranch he labels
            r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word initial =
              certificate.trajectory query := by
  filter_upwards [ae_extendedReduction_physicalOpenGapBranch_eq_query_and_length_le
    data hd he tau] with initial rigid
  intro certificate r query queryIn labels word member
  let permutation := labels.trans r.lineParticleEquiv.symm
  let mapped := definition73CollisionWordRelabelEquiv permutation word
  have mappedMember : initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
      he r.lineParticleEquiv r.realClockOrigin
      ((query : ℝ) + r.realClockOrigin) mapped).source :=
    (definition73PhysicalOpenGapCollisionWordBranch_source_relabel_iff
      he labels r.lineParticleEquiv r.realClockOrigin
      ((query : ℝ) + r.realClockOrigin) word initial).mpr member
  obtain ⟨bounded, output⟩ := rigid certificate r query queryIn mapped mappedMember
  have length : mapped.length = word.length :=
    definition73CollisionWordRelabelEquiv_length permutation word
  refine ⟨length ▸ bounded, ?_⟩
  have same := definition73PhysicalOpenGapCollisionWordBranch_apply_relabel
    he labels r.lineParticleEquiv r.realClockOrigin
      ((query : ℝ) + r.realClockOrigin) word initial
  exact same.symm.trans output

/-- For ANY original labeling, actual coverage and rigidity identify the
finite measurable choice with the actual physical query. No admission,
phase-alignment or measurable-selection premise remains. -/
theorem ae_extendedReduction_finiteOpenGapWordChoice_eq_query
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (labels : NormalizedLineLabeling data.incidence),
        definition73PhysicalOpenGapWordChoice he labels r.realClockOrigin
          ((query : ℝ) + r.realClockOrigin)
          (definition73BoundedCollisionWords data.incidence data.incidence.atomCount) initial =
            certificate.trajectory query := by
  filter_upwards [ae_extendedReduction_allLabels_physicalOpenGapBranch_eq_query
    data hd he tau] with initial rigid
  intro certificate r query queryIn labels
  obtain ⟨word, bounded, member, _reader⟩ :=
    certificate.associatedReduction_physicalQuery_boundedOpenGapCollisionBranch r query queryIn
  simp only [certificate.initial] at member
  let permutation := r.lineParticleEquiv.trans labels.symm
  let mapped := definition73CollisionWordRelabelEquiv permutation word
  have mappedBound : mapped.length ≤ data.incidence.atomCount := by
    rw [definition73CollisionWordRelabelEquiv_length]
    exact bounded
  have mappedMember : initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
      he labels r.realClockOrigin ((query : ℝ) + r.realClockOrigin) mapped).source :=
    (definition73PhysicalOpenGapCollisionWordBranch_source_relabel_iff
      he r.lineParticleEquiv labels r.realClockOrigin
      ((query : ℝ) + r.realClockOrigin) word initial).mpr member
  have covered : ∃ candidate ∈
      definition73BoundedCollisionWords data.incidence data.incidence.atomCount,
      initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
        he labels r.realClockOrigin ((query : ℝ) + r.realClockOrigin) candidate).source :=
    ⟨mapped, (mem_definition73BoundedCollisionWords_iff _ _).mpr mappedBound, mappedMember⟩
  obtain ⟨selected, _inList, source, chosen⟩ :=
    definition73PhysicalOpenGapWordChoice_eq_admitted he labels r.realClockOrigin
      ((query : ℝ) + r.realClockOrigin)
      (definition73BoundedCollisionWords data.incidence data.incidence.atomCount) initial covered
  exact chosen.trans (rigid certificate r query queryIn labels selected source).2

/-- ONE jointly measurable map on real query times and the entire physical
input agrees with EVERY supplied actual reduction on one initial AE set.
It is an extension, not an assertion that actual support is measurable. -/
theorem exists_measurable_extendedReduction_query_extension
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∃ extension : ℝ × Configuration d data.incidence.lineCount →
        Configuration d data.incidence.lineCount,
      Measurable extension ∧
        ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
          ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
            (_r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
            (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau),
            extension ((query : ℝ), initial) = certificate.trajectory query := by
  let labels : NormalizedLineLabeling data.incidence := Identity.equivFin
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let words := definition73BoundedCollisionWords data.incidence data.incidence.atomCount
  let extension (state : ℝ × Configuration d data.incidence.lineCount) :=
    definition73PhysicalOpenGapWordChoice he labels origin (state.1 + origin) words state.2
  refine ⟨extension, ?_, ?_⟩
  · exact (measurable_definition73PhysicalOpenGapWordChoice_joint he labels words).comp
      ((measurable_const.prodMk (measurable_fst.add measurable_const)).prodMk measurable_snd)
  · filter_upwards [ae_extendedReduction_finiteOpenGapWordChoice_eq_query
      data hd he tau] with initial rigid
    intro certificate r query queryIn
    exact rigid certificate r query queryIn labels

end

end Boltzmann.Molecule
