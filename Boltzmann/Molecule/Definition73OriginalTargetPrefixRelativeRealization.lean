import Boltzmann.Molecule.Definition73OriginalTargetPrefixPrescribedReduction
import Boltzmann.Molecule.Definition73OriginalTargetPrefixLayerCriterion
import Boltzmann.Molecule.GoverningSoundness

/-!
# The actual prescribed prefix candidate realizes the original relative view

Locked source: Definitions 3.7--3.8, Remark 3.9 and the COMPLETE Definition
3.17 / Footnote 6, arXiv:2408.07818v3, printed pages 27--30; the existing
induced atom-submolecule boundary is Definition 8.1(3), printed page 68.

The actual positive prescribed candidate has the SAME all-particle line
equivalence already constructed from the original physical labels. Its
genuine maximal-piece owner follows from the auxiliary associated reduction
through the relayer's exact horizon cast. The C-only singleton-segment
theorem identifies the required oriented first edge with that same C-edge.
No label, piece or atom alignment is assumed, including on untouched lines.

With explicit original fullness and the exact retained-atom layer bound,
the UNCHANGED Definition317PositiveCandidateSubmoleculeRealization is then
constructed field by field. Its incidence certificate is the proved literal
original-prefix certificate, and its atom-incident line map is the SAME
all-line equivalence. An original upper-layer bound derives the retained
bound as a sufficient specialization; no unconditional multilayer claim is
made. Empty retained sets and atom-free particle lines remain included.

The trajectory is the actual closed history's incoming free continuation,
and the candidate uses the original tau and the printed positive band.
This does not select or validate a history oracle, solve the zero-layer
first band, identify the original unrestricted future, or assert a full
molecule-data isomorphism preserving original links and line lifetimes.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem castMaximalPiece_particle
    {d N : ℕ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (piece : MaximalTrajectoryLinearPiece trajectory first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)) piece).1.particle =
      piece.1.particle := by
  subst last
  rfl

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "WordC" => physicalCollisionWordRawIncidence_isCMolecule Word
local notation "WordLabels" => RegularTrajectoryOn.strictPastCollisionWordLineLabeling Regular
local notation "LineEquiv" => definition73OriginalTargetPrefixLineEquiv
  hWF labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))
local notation "Candidate" => definition73OriginalTargetPrefixPrescribedCandidate
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
    hd prescribedEll positive band

/-- The genuine actual prescribed candidate has the SAME original physical
line correspondence on ALL lines, including those with no retained atom. -/
def definition73OriginalTargetPrefixPrescribedCandidate_lineRealization :
    Definition317PositiveCandidateLineRealization labels Candidate := by
  refine { lineEquiv := LineEquiv, particleLabel_map := ?_ }
  intro segment
  have queryPositive : 0 < query := by
    have ellPositive : 0 < (prescribedEll : ℝ≥0) := by
      exact_mod_cast (Nat.zero_lt_one.trans_le positive)
    exact (mul_pos ellPositive tau.2).trans_le band.1
  have owner := (definition73OriginalTargetPrefixWordReduction_segmentPieceEquiv_spec
    hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
      hd queryPositive segment).1
  have particle : ((Candidate).reduction.segmentPieceEquiv segment).1.particle =
      WordLabels ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)) := by
    change ((definition73OriginalTargetPrefixPrescribedReduction hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hd prescribedEll positive
        band).segmentPieceEquiv segment).1.particle = _
    unfold definition73OriginalTargetPrefixPrescribedReduction
    rw [AssociatedTopologicalReduction.toPrescribedWithLayers_segmentPieceEquiv]
    exact (castMaximalPiece_particle
      (definition73OriginalTargetPrefixWordReduction_horizon hWF labels presentations tau
        hepsilon state hregular hD hinjective query queryPositive) _).trans owner
  have firstEdge := (WordC).orientedCSkeletonEdge_firstEdge
    (Candidate).reduction.moleculeWellFormed.linePathWellFormed segment
  have edgeParticle :
      labels (LineEquiv ((WordRaw).lineOfEdge
        ((WordRaw).orientedCSkeletonEdge
          (Candidate).reduction.moleculeWellFormed.linePathWellFormed segment).firstEdge)) =
        WordLabels ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)) := by
    refine (congrArg (fun edge : (WordRaw).Edge => labels (LineEquiv
      ((WordRaw).lineOfEdge edge))) firstEdge).trans ?_
    change labels (labels.symm ((physicalCollisionWordLineEquivIdentity Word).symm
      ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)))) = _
    exact labels.apply_symm_apply _
  exact particle.trans edgeParticle.symm

/-- The exact retained-layer bound completes the EXISTING strong relative
certificate, with literal original incidence and the SAME all-line map. -/
def definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization
    (hfull : target.IsFull)
    (retainedBound : ∀ atom : RetainedSubmoleculeAtom target Selected,
      (target.layers.atomLayer atom.1).1 ≤ prescribedEll) :
    Definition317PositiveCandidateSubmoleculeRealization labels Candidate Selected where
  lineRealization := definition73OriginalTargetPrefixPrescribedCandidate_lineRealization
    hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
      hd prescribedEll positive band
  submoleculeRealization := definition73OriginalTargetPrefixSubmoleculeRealization
    hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
      hfull prescribedEll positive
  ambientLowestLayerPositive := by omega
  atomLayer_map :=
    (definition73OriginalTargetPrefixSubmoleculeRealization_uncappedLayers_iff hWF hC
      firstLayer labels presentations tau hepsilon state hregular hD hinjective query hfull
        prescribedEll positive band).mpr retainedBound
  atomIncidentLine_map := by
    intro line
    rfl

/-- The original upper-layer bound is a sufficient derived condition for
the exact retained-layer field; in particular this covers original [1,1]. -/
def definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization_of_upper_le
    (hfull : target.IsFull) (upper : target.layers.bounds.ellHi ≤ prescribedEll) :
    Definition317PositiveCandidateSubmoleculeRealization labels Candidate Selected :=
  definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization hWF hC
    firstLayer labels presentations tau hepsilon state hregular hD hinjective query hd
      prescribedEll positive band hfull
      (fun retained => (target.layers.atomLayer retained.1).le_upper.trans upper)

end

end Boltzmann.Molecule.MoleculeData.WellFormed
