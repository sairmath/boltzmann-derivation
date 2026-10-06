module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Gluing
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardMap
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.RootedPenroseRetainedIntrinsic
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Component recovery for the equation-(5.26) gluing candidate

The canonical gluing candidate is a literal disjoint union of the unrooted
retained coordinate and the discarded coordinate.  This file first identifies
the components carrying an external label in `[1,s]` with exactly the left
component image.  Hence every certified creation trace whose literal target is
the glued candidate selects precisely that image as its retained component
carrier.

The existence of such a trace is not proved here.  Later recovery statements
therefore retain the exact equation-(5.25) creation predicate as an explicit
premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation526PhysicalPairRepresentative

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- The complete components of the glued candidate originating in its
canonically unrooted retained coordinate. -/
abbrev gluedCandidateLeftComponents
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Finset pair.gluedCandidate.data.incidence.MoleculeComponent :=
  MoleculeData.disjointUnionDataLeftComponents
    pair.retainedBeforeExternalReroot.data pair.discarded.data
    pair.retainedBeforeExternalReroot_bounds_eq_discarded

/-- The complete components of the glued candidate originating in its
discarded coordinate. -/
abbrev gluedCandidateRightComponents
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Finset pair.gluedCandidate.data.incidence.MoleculeComponent :=
  MoleculeData.disjointUnionDataRightComponents
    pair.retainedBeforeExternalReroot.data pair.discarded.data
    pair.retainedBeforeExternalReroot_bounds_eq_discarded

/-- The canonical restriction of the glued candidate to its left component
image recovers the unrooted retained coordinate, preserving every physical
line label. -/
def gluedCandidateLeftCanonicalRestrictionPhysicalIso
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    PhysicalLabeledMoleculeIso pair.retainedBeforeExternalReroot
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        pair.gluedCandidate pair.gluedCandidateLeftComponents) where
  dataIso := MoleculeData.disjointUnionLeftCanonicalRestrictionDataIso
    pair.retainedBeforeExternalReroot.data pair.discarded.data
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot.wellFormed pair.discarded.wellFormed
  label_map line := by
    change (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      pair.gluedCandidate pair.gluedCandidateLeftComponents).labels
        ((MoleculeData.disjointUnionLeftRestrictionIncidenceIso
          pair.retainedBeforeExternalReroot.data pair.discarded.data
          pair.retainedBeforeExternalReroot_bounds_eq_discarded
          pair.retainedBeforeExternalReroot.wellFormed
          pair.discarded.wellFormed).lineEquiv line) =
      pair.retainedBeforeExternalReroot.labels line
    rw [MoleculeData.disjointUnionLeftRestrictionIncidenceIso_lineEquiv]
    rw [ComponentRestrictionConstruction.componentRestrictionLabeledMolecule_labels_naming]
    exact pair.gluedCandidate_label_inl line

/-- The canonical restriction of the glued candidate to its right component
image recovers the discarded coordinate, preserving every physical label. -/
def gluedCandidateRightCanonicalRestrictionPhysicalIso
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    PhysicalLabeledMoleculeIso pair.discarded
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        pair.gluedCandidate pair.gluedCandidateRightComponents) where
  dataIso := MoleculeData.disjointUnionRightCanonicalRestrictionDataIso
    pair.retainedBeforeExternalReroot.data pair.discarded.data
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot.wellFormed pair.discarded.wellFormed
  label_map line := by
    change (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      pair.gluedCandidate pair.gluedCandidateRightComponents).labels
        ((MoleculeData.disjointUnionRightRestrictionIncidenceIso
          pair.retainedBeforeExternalReroot.data pair.discarded.data
          pair.retainedBeforeExternalReroot_bounds_eq_discarded
          pair.retainedBeforeExternalReroot.wellFormed
          pair.discarded.wellFormed).lineEquiv line) =
      pair.discarded.labels line
    rw [MoleculeData.disjointUnionRightRestrictionIncidenceIso_lineEquiv]
    rw [ComponentRestrictionConstruction.componentRestrictionLabeledMolecule_labels_naming]
    exact pair.gluedCandidate_label_inr line

/-- A glued-candidate component lies in the left summand exactly when it owns
a line whose physical label belongs to the external interval `[1,s]`.

The forward implication uses the Definition-5.7 requirement that every
component of the printed retained molecule contains a root.  The reverse
implication uses the exact complement law for the discarded labels. -/
theorem mem_gluedCandidateLeftComponents_iff_exists_line_label_mem_Icc
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (component : Definition57ExactComponent pair.gluedCandidate) :
    component ∈ pair.gluedCandidateLeftComponents ↔
      ∃ line : pair.gluedCandidate.data.incidence.Line,
        definition57ExactComponentOfLine pair.gluedCandidate line = component ∧
          pair.gluedCandidate.labels line ∈ Finset.Icc 1 s := by
  let left := pair.retainedBeforeExternalReroot
  let right := pair.discarded
  constructor
  · intro hcomponent
    change component ∈
      RawIncidence.disjointUnionLeftComponents
        left.data.incidence right.data.incidence at hcomponent
    obtain ⟨sourceComponent, hcomponent⟩ :=
      (RawIncidence.mem_disjointUnionLeftComponents_iff
        left.data.incidence right.data.incidence component).mp hcomponent
    obtain ⟨line, hroot, hlineComponent⟩ :=
      pair.retained_exactCommonRepresentativeConditions.2.2.2.1
        sourceComponent
    change left.data.incidence.Line at line
    change left.data.incidence.moleculeComponentOfLine
      left.wellFormed.lineEndWellFormed line = sourceComponent at hlineComponent
    refine ⟨RawIncidence.inlLine
      left.data.incidence right.data.incidence line, ?_, ?_⟩
    · change (RawIncidence.disjointUnion
        left.data.incidence right.data.incidence).moleculeComponentOfLine
          (RawIncidence.disjointUnionLineEndWellFormed
            left.data.incidence right.data.incidence
            left.wellFormed.lineEndWellFormed
            right.wellFormed.lineEndWellFormed)
          (RawIncidence.inlLine
            left.data.incidence right.data.incidence line) = component
      rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
          left.data.incidence right.data.incidence
          left.wellFormed.lineEndWellFormed
          right.wellFormed.lineEndWellFormed line,
        RawIncidence.disjointUnionComponentEquiv_inl, hlineComponent]
      exact hcomponent.symm
    · have hlabel : pair.retained.1.labels line ∈
          pair.retained.1.labels.rootLabelSet pair.retained.1.data.layers :=
        (pair.retained.1.labels.mem_rootLabelSet
          pair.retained.1.data.layers (pair.retained.1.labels line)).mpr
            ⟨line, hroot, rfl⟩
      rw [pair.retained_rootLabelSet_eq] at hlabel
      change left.labels line ∈ Finset.Icc 1 s at hlabel
      rw [pair.gluedCandidate_label_inl]
      exact hlabel
  · rintro ⟨line, hcomponent, hlabel⟩
    refine (RawIncidence.disjointUnion_line_cases
      pair.retainedBeforeExternalReroot.data.incidence
      pair.discarded.data.incidence
      (fun targetLine =>
        definition57ExactComponentOfLine pair.gluedCandidate targetLine =
            component →
          pair.gluedCandidate.labels targetLine ∈ Finset.Icc 1 s →
          component ∈ pair.gluedCandidateLeftComponents)
      ?_ ?_ line) hcomponent hlabel
    · intro sourceLine hsourceComponent _
      rw [← hsourceComponent]
      exact MoleculeData.lineInDisjointUnionLeftComponents_inl
        pair.retainedBeforeExternalReroot.data pair.discarded.data
        pair.retainedBeforeExternalReroot_bounds_eq_discarded
        pair.retainedBeforeExternalReroot.wellFormed.lineEndWellFormed
        pair.discarded.wellFormed.lineEndWellFormed sourceLine
    · intro sourceLine _ hsourceLabel
      rw [pair.gluedCandidate_label_inr] at hsourceLabel
      have hrootLabel : pair.discarded.labels sourceLine ∈
          pair.retained.1.labels.rootLabelSet pair.retained.1.data.layers := by
        rw [pair.retained_rootLabelSet_eq]
        exact hsourceLabel
      obtain ⟨rootLine, _hroot, hrootLineLabel⟩ :=
        (pair.retained.1.labels.mem_rootLabelSet
          pair.retained.1.data.layers
          (pair.discarded.labels sourceLine)).mp hrootLabel
      have hleftLabel : pair.discarded.labels sourceLine ∈
          pair.retainedBeforeExternalReroot.labels.labelSet := by
        rw [pair.retainedBeforeExternalReroot_labelSet]
        exact (pair.retained.1.labels.mem_labelSet
          (pair.discarded.labels sourceLine)).mpr
            ⟨rootLine, hrootLineLabel⟩
      have hrightLabel : pair.discarded.labels sourceLine ∈
          pair.discarded.labels.labelSet :=
        (pair.discarded.labels.mem_labelSet
          (pair.discarded.labels sourceLine)).mpr ⟨sourceLine, rfl⟩
      exact False.elim
        ((Finset.disjoint_left.mp
          pair.retainedBeforeExternalReroot_labels_disjoint_discarded)
            hleftLabel hrightLabel)

/-- Any certified creation trace ending literally at the glued candidate
selects exactly the left disjoint-union component image as retained. -/
theorem targetRetainedComponents_eq_gluedCandidateLeftComponents
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule pair.gluedCandidate)
    (s_le_N : s ≤ N) :
    trace.targetRetainedComponents s_le_N =
      pair.gluedCandidateLeftComponents := by
  ext component
  rw [trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc,
    pair.mem_gluedCandidateLeftComponents_iff_exists_line_label_mem_Icc]

/-- The right disjoint-union component image is exactly the complement of the
left image among all glued-candidate components. -/
theorem mem_gluedCandidateRightComponents_iff_not_mem_left
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (component : Definition57ExactComponent pair.gluedCandidate) :
    component ∈ pair.gluedCandidateRightComponents ↔
      component ∉ pair.gluedCandidateLeftComponents := by
  constructor
  · intro hright hleft
    exact (Finset.disjoint_left.mp
      (RawIncidence.disjointUnion_leftComponents_disjoint_rightComponents
        pair.retainedBeforeExternalReroot.data.incidence
        pair.discarded.data.incidence)) hleft hright
  · intro hnotLeft
    rcases RawIncidence.disjointUnion_component_mem_left_or_right
        pair.retainedBeforeExternalReroot.data.incidence
        pair.discarded.data.incidence component with hleft | hright
    · exact False.elim (hnotLeft hleft)
    · exact hright

/-- Any certified creation trace ending literally at the glued candidate
selects exactly the right disjoint-union component image as discarded. -/
theorem targetDiscardedComponents_eq_gluedCandidateRightComponents
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule pair.gluedCandidate)
    (s_le_N : s ≤ N) :
    trace.targetDiscardedComponents s_le_N =
      pair.gluedCandidateRightComponents := by
  ext component
  rw [trace.mem_targetDiscardedComponents_iff,
    pair.targetRetainedComponents_eq_gluedCandidateLeftComponents trace s_le_N,
    pair.mem_gluedCandidateRightComponents_iff_not_mem_left]

/-- Left-summand recovery rewritten on the retained component carrier selected
by a certified trace ending at the glued candidate. -/
def gluedCandidateLeftCanonicalRestrictionPhysicalIsoForTrace
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule pair.gluedCandidate)
    (s_le_N : s ≤ N) :
    PhysicalLabeledMoleculeIso pair.retainedBeforeExternalReroot
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        pair.gluedCandidate (trace.targetRetainedComponents s_le_N)) := by
  rw [pair.targetRetainedComponents_eq_gluedCandidateLeftComponents
    trace s_le_N]
  exact pair.gluedCandidateLeftCanonicalRestrictionPhysicalIso

/-- Right-summand recovery rewritten on the discarded component carrier
selected by a certified trace ending at the glued candidate. -/
def gluedCandidateRightCanonicalRestrictionPhysicalIsoForTrace
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule pair.gluedCandidate)
    (s_le_N : s ≤ N) :
    PhysicalLabeledMoleculeIso pair.discarded
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        pair.gluedCandidate (trace.targetDiscardedComponents s_le_N)) := by
  rw [pair.targetDiscardedComponents_eq_gluedCandidateRightComponents
    trace s_le_N]
  exact pair.gluedCandidateRightCanonicalRestrictionPhysicalIso

/-- If the glued candidate is certified as an equation-(5.25) creation
target, an explicit canonical split boundary recovers the original printed
pair class.

The numerical hypothesis `2 <= Lambda` is retained because it is required by
the regular/error classification field of the split boundary.  No creation
certificate is constructed by this theorem. -/
theorem exists_physicalSplit_pairProjection_eq_of_gluedCandidate_created
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (s_le_N : s ≤ N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N pair.gluedCandidate) :
    ∃ split : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitPairProjection split =
        definition510Equation526PhysicalPairClass pair := by
  rcases created with ⟨base, F, schedule, ⟨trace⟩⟩
  let source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N :=
    ⟨base, F, ⟨pair.gluedCandidate, ⟨schedule, ⟨trace⟩⟩⟩⟩
  let split := definition510Equation526PhysicalCanonicalSplitBoundary
    source two_le_Lambda schedule trace
  refine ⟨split, ?_⟩
  apply (definition510Equation526PhysicalPairClass_eq_iff
    split.physicalEquation526Pair pair).mpr
  constructor
  · refine ⟨?_⟩
    let leftRecovery :=
      pair.gluedCandidateLeftCanonicalRestrictionPhysicalIsoForTrace
        trace s_le_N
    let rerootRecovery := definition57RerootPhysicalLabeledMoleculeIso
      leftRecovery (Finset.Icc 1 s)
    change PhysicalLabeledMoleculeIso
      split.physicalEquation526Pair.retained.1 pair.retained.1
    exact (pair.retainedPhysicalIsoRerootBeforeExternal.trans
      rerootRecovery).symm
  · refine ⟨?_⟩
    exact (pair.gluedCandidateRightCanonicalRestrictionPhysicalIsoForTrace
      trace s_le_N).symm

/-- Under the same explicit creation certificate, the original printed pair
lies in the realized range of the total physical equation-(5.26) forward map.
This is an individual conditional range theorem, not surjectivity onto the
broad printed pair carrier. -/
theorem physicalPairClass_mem_forwardRange_of_gluedCandidate_created
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (s_le_N : s ≤ N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N pair.gluedCandidate) :
    definition510Equation526PhysicalPairClass pair ∈
      Set.range (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda) := by
  rcases pair.exists_physicalSplit_pairProjection_eq_of_gluedCandidate_created
      s_le_N two_le_Lambda created with ⟨split, hpair⟩
  refine ⟨definition510Equation526PhysicalSplitCreatedProjection split, ?_⟩
  rw [definition510Equation526PhysicalForwardMap_createdProjection, hpair]

end Definition510Equation526PhysicalPairRepresentative

end

end Boltzmann.HardSphere
