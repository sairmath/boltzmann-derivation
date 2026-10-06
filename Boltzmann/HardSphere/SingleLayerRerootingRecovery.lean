module

public import Boltzmann.HardSphere.SingleLayerRerooting
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Recovery boundary for single-layer rerooting

Rerooting generally discards the original finish layer of every non-root
particle line.  On a molecule supported on one physical layer, however,
there is only one possible physical finish: the top layer.  Consequently,
rerooting by exactly the molecule's existing root-label set preserves all
stored data up to a physical-label-preserving molecule isomorphism.

The final section names the additional condition under which the existing
root-label set is the full physical label set.  This condition is kept as an
explicit hypothesis; no source carrier is asserted to satisfy it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- On a single-layer molecule, a non-root line has the unique possible
physical finish, namely the top layer. -/
theorem definition57FinishLayer_eq_top_of_singleLayer_of_not_isRootLine
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (line : M.data.incidence.Line)
    (hnotRoot : ¬ M.data.layers.IsRootLine line) :
    M.data.layers.finishLayer line =
      .physical M.data.layers.bounds.top := by
  cases hfinish : M.data.layers.finishLayer line with
  | rootSentinel =>
      exact (hnotRoot hfinish).elim
  | physical finish =>
      congr 1
      apply Subtype.ext
      change finish.1 = M.data.layers.bounds.ellHi
      apply Nat.le_antisymm
      · exact AtomLayer.le_upper finish
      · have hhi_lo :
            M.data.layers.bounds.ellHi =
              M.data.layers.bounds.ellLo :=
          hsingle.2.trans hsingle.1.symm
        exact hhi_lo.le.trans (AtomLayer.lower_le finish)

/-- Injectivity of physical labels identifies membership in the intrinsic
root-label set with root status of the given line. -/
theorem definition57Label_mem_rootLabelSet_iff_isRootLine
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    M.labels line ∈ M.labels.rootLabelSet M.data.layers ↔
      M.data.layers.IsRootLine line := by
  constructor
  · intro hlabel
    obtain ⟨rootLine, hroot, hsameLabel⟩ :=
      (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mp hlabel
    have hline : rootLine = line := M.labels.injective hsameLabel
    simpa [hline] using hroot
  · intro hroot
    exact (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mpr
      ⟨line, hroot, rfl⟩

/-- On a single-layer molecule, rerooting by a finite set equal to the
intrinsic root-label set leaves every finish value unchanged. -/
theorem definition57RerootLayerData_finishLayer_eq_of_singleLayer
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (rootLabels : Finset ℕ)
    (hrootLabels : rootLabels = M.labels.rootLabelSet M.data.layers)
    (line : M.data.incidence.Line) :
    (definition57RerootLayerData M rootLabels).finishLayer line =
      M.data.layers.finishLayer line := by
  change
    (if M.labels line ∈ rootLabels then
        .rootSentinel
      else
        .physical M.data.layers.bounds.top) =
      M.data.layers.finishLayer line
  rw [hrootLabels]
  by_cases hroot : M.data.layers.IsRootLine line
  · have hmem :
        M.labels line ∈ M.labels.rootLabelSet M.data.layers :=
      (definition57Label_mem_rootLabelSet_iff_isRootLine M line).mpr hroot
    rw [ite_eq_left hmem, hroot]
  · have hnotMem :
        M.labels line ∉ M.labels.rootLabelSet M.data.layers := by
      simpa only [definition57Label_mem_rootLabelSet_iff_isRootLine] using hroot
    rw [ite_eq_right hnotMem]
    exact
      (definition57FinishLayer_eq_top_of_singleLayer_of_not_isRootLine
        M hsingle line hroot).symm

/-- The identity renaming of every carrier becomes a complete molecule-data
isomorphism once the single-layer recovery criterion fixes finish values. -/
def definition57RerootMoleculeDataIsoOfSingleLayer
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (rootLabels : Finset ℕ)
    (hrootLabels : rootLabels = M.labels.rootLabelSet M.data.layers) :
    MoleculeDataIso M.data (definition57RerootMoleculeData M rootLabels) where
  incidenceIso := RawIncidenceIso.refl M.data.incidence
  bounds_eq := rfl
  atomLayer_map _ := rfl
  startLayer_map _ := rfl
  finishLayer_map line := by
    change FinishLayer.exactCode
        ((definition57RerootLayerData M rootLabels).finishLayer line) =
      FinishLayer.exactCode (M.data.layers.finishLayer line)
    rw [definition57RerootLayerData_finishLayer_eq_of_singleLayer
      M hsingle rootLabels hrootLabels line]
    rfl
  linkEnds_map link := by
    exact (MoleculeDataIso.refl M.data).linkEnds_map link

/-- Rerooting a single-layer molecule by a finite set equal to its current
root-label set preserves its complete physical labeled-molecule structure. -/
def definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (rootLabels : Finset ℕ)
    (hrootLabels : rootLabels = M.labels.rootLabelSet M.data.layers) :
    PhysicalLabeledMoleculeIso M
      (definition57RerootLabeledMolecule M rootLabels) where
  dataIso := definition57RerootMoleculeDataIsoOfSingleLayer M hsingle
    rootLabels hrootLabels
  label_map _ := rfl

/-- Exact-set specialization of single-layer rerooting recovery. -/
def definition57PhysicalLabeledMoleculeIsoRerootByRootLabelSet
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M) :
    PhysicalLabeledMoleculeIso M
      (definition57RerootLabeledMolecule M
        (M.labels.rootLabelSet M.data.layers)) :=
  definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer M hsingle
    (M.labels.rootLabelSet M.data.layers) rfl

/-- Every particle line is already a root, expressed solely through the
finite physical-label sets carried by a labeled molecule. -/
def Definition57AllLinesRoot (M : LabeledMolecule) : Prop :=
  M.labels.rootLabelSet M.data.layers = M.labels.labelSet

/-- The finite-set predicate for all lines being roots has the expected
pointwise meaning. -/
theorem definition57AllLinesRoot_iff
    (M : LabeledMolecule) :
    Definition57AllLinesRoot M ↔
      ∀ line : M.data.incidence.Line,
        M.data.layers.IsRootLine line := by
  constructor
  · intro hall line
    apply (definition57Label_mem_rootLabelSet_iff_isRootLine M line).mp
    rw [hall]
    exact (M.labels.mem_labelSet (M.labels line)).mpr ⟨line, rfl⟩
  · intro hall
    ext label
    constructor
    · intro hroot
      obtain ⟨line, _, hline⟩ :=
        (M.labels.mem_rootLabelSet M.data.layers label).mp hroot
      exact (M.labels.mem_labelSet label).mpr ⟨line, hline⟩
    · intro hlabel
      obtain ⟨line, hline⟩ := (M.labels.mem_labelSet label).mp hlabel
      exact (M.labels.mem_rootLabelSet M.data.layers label).mpr
        ⟨line, hall line, hline⟩

/-- Rerooting by the full physical label set always produces a molecule for
which every line is a root. -/
theorem definition57RerootByLabelSet_allLinesRoot
    (M : LabeledMolecule) :
    Definition57AllLinesRoot
      (definition57RerootLabeledMolecule M M.labels.labelSet) := by
  unfold Definition57AllLinesRoot
  rw [definition57RerootLabeledMolecule_rootLabelSet,
    definition57RerootLabeledMolecule_labelSet, Finset.inter_self]

/-- Rerooting by the full physical label set preserves a single-layer
molecule precisely under the explicit all-lines-root source hypothesis. -/
def definition57PhysicalLabeledMoleculeIsoRerootByLabelSet
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (hallRoot : Definition57AllLinesRoot M) :
    PhysicalLabeledMoleculeIso M
      (definition57RerootLabeledMolecule M M.labels.labelSet) :=
  definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer M hsingle
    M.labels.labelSet hallRoot.symm

/-- On a single-layer molecule, physical recoverability after declaring all
labels to be roots is equivalent to the source already having every line as
a root.  This is the exact information-loss boundary for full-label
rerooting under the strict physical quotient. -/
theorem definition57PhysicalLabeledMoleculeEquivalent_rerootByLabelSet_iff
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M) :
    PhysicalLabeledMoleculeEquivalent M
        (definition57RerootLabeledMolecule M M.labels.labelSet) ↔
      Definition57AllLinesRoot M := by
  constructor
  · rintro ⟨iso⟩
    unfold Definition57AllLinesRoot
    have htarget :
        (definition57RerootLabeledMolecule M M.labels.labelSet).labels.rootLabelSet
            (definition57RerootLabeledMolecule M M.labels.labelSet).data.layers =
          (definition57RerootLabeledMolecule M M.labels.labelSet).labels.labelSet :=
      definition57RerootByLabelSet_allLinesRoot M
    exact iso.rootLabelSet_eq.symm.trans (htarget.trans iso.labelSet_eq)
  · intro hallRoot
    exact ⟨definition57PhysicalLabeledMoleculeIsoRerootByLabelSet
      M hsingle hallRoot⟩

/-- The full-label reroot is still supported on the original single layer. -/
theorem definition57RerootByLabelSet_isSingleLayerAt
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M) :
    Definition57IsSingleLayerAt ell
      (definition57RerootLabeledMolecule M M.labels.labelSet) :=
  (definition57RerootLabeledMolecule_isSingleLayerAt_iff
    M M.labels.labelSet ell).mpr hsingle

end

end Boltzmann.HardSphere
