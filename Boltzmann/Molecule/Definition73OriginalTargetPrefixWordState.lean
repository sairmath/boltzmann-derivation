module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPortEdges
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# The actual strict word's literal original-prefix state

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8,
Definition 3.17 with its complete Footnote 6, and Definition 7.3(1)--(2),
equations (7.3)--(7.4), and Remark 7.4(1), printed pages 25--30 and 64--65.

The SAME actual chronological atom and gap-edge decoders pull back the
EXISTING all-line prefix state. A retained edge reads its literal original
phase; an untouched particle reads its ORIGINAL bottom phase through its
synthetic empty edge. The time is both the original atom coordinate and
the SAME actual strict collision clock. Every raw port reads the phase
of its SAME decoded original port edge.

Any genuine word presentation decodes to a genuine four-port presentation
at its original atom: source exhaustivity uses the entire retained port
equivalence, and serial pairing uses the proved biconditional. Original
presentation independence then proves actual word regularity, including
possible simultaneous swaps of the two physical collision slots. No
orientation, phase alignment, equal-count or contact premise is added.

The original C-kind, well-formedness, first layer one, complete regular
state, whole domain D and injective clocks stay explicit. No fullness or
one-layer upper bound is required. Empty words, untouched original lines
and the strict query cutoff remain. This packet does not yet identify the
word assembly with a trajectory, construct a prescribed reduction, erase
initial links, assert RawIncidenceIso or identify the governing oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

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

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "PortEquiv" => definition73OriginalTargetPrefixPortEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "EdgeEquiv" => definition73OriginalTargetPrefixEdgeEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))
local notation "PrefixState" =>
  MoleculeData.allLineAtomPrefixRealAssociatedState target hWF Selected state

/-- Literal pullback of the actual all-line prefix state through the SAME
complete gap decoder and original chronological atom decoder. -/
def definition73OriginalTargetPrefixWordState :
    Definition73AllEdgeRealAssociatedVariables d WordRaw :=
  (fun edge => (PrefixState).1
    (target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge)),
    fun atom => state.2 ((AtomEquiv) atom).1)

local notation "WordState" => definition73OriginalTargetPrefixWordState
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query

/-- Every actual word atom reads its SAME original real time coordinate. -/
theorem definition73OriginalTargetPrefixWordState_atomTime (atom : (WordRaw).Atom) :
    (WordState).2 atom = state.2 ((AtomEquiv) atom).1 := rfl

/-- The original coordinate is the SAME actual strict-past collision time,
not merely a time with the same physical pair. -/
theorem definition73OriginalTargetPrefixWordState_collisionTime (atom : (WordRaw).Atom) :
    (WordState).2 atom = ((Regular).strictPastCollisionWordAtomTime atom : ℝ) :=
  definition73OriginalTargetPrefixAtomEquiv_time hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query atom

/-- The inverse real-edge summand reads the literal retained original
phase, without substituting a synthetic edge or an arbitrary edge on its line. -/
theorem definition73OriginalTargetPrefixWordState_retained
    (edge : RetainedSubmoleculeEdge target Selected) :
    (WordState).1 ((EdgeEquiv).symm (Sum.inl edge)) = state.1 edge.1 := by
  change (PrefixState).1 (target.allLineAtomPrefixEdgeEquivIdentity Selected
    ((EdgeEquiv) ((EdgeEquiv).symm (Sum.inl edge)))) = _
  rw [(EdgeEquiv).apply_symm_apply]
  exact target.allLineAtomPrefixRealAssociatedState_retained hWF Selected state edge

/-- An untouched physical particle keeps its own ORIGINAL bottom phase.
Its actual gap decodes to the synthetic-empty summand, not to a retained
original bottom-edge identity. -/
theorem definition73OriginalTargetPrefixWordState_untouched
    (particle : Fin target.incidence.lineCount)
    (noAtoms : ¬ target.incidence.LineIntersectsAtomSet Selected (labels.symm particle))
    (gap : Fin (physicalCollisionWordTouchCount Word particle + 1)) :
    (WordState).1 (physicalCollisionWordGapEdge Word particle gap) =
      state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf (labels.symm particle)).1 := by
  change (PrefixState).1 (target.allLineAtomPrefixEdgeEquivIdentity Selected
    ((EdgeEquiv) (physicalCollisionWordGapEdge Word particle gap))) = _
  rw [definition73OriginalTargetPrefixEdgeEquiv_untouched hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query particle noAtoms gap]
  exact target.allLineAtomPrefixRealAssociatedState_synthetic hWF Selected state
    ⟨labels.symm particle, noAtoms⟩

/-- The exact port-edge square makes every incoming and outgoing phase
the literal phase of the SAME decoded original port edge. -/
theorem definition73OriginalTargetPrefixWordState_portEdge (port : (WordRaw).Port) :
    (WordState).1 ((WordRaw).portEdge port) =
      state.1 (target.incidence.portEdge ((PortEquiv) port).1) := by
  change (PrefixState).1 (target.allLineAtomPrefixEdgeEquivIdentity Selected
    ((EdgeEquiv) ((WordRaw).portEdge port))) = _
  rw [definition73OriginalTargetPrefixEdgeEquiv_portEdge hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query port]
  exact target.allLineAtomPrefixRealAssociatedState_retained hWF Selected state _

private theorem decodedPort_mem_side
    (atom : (WordRaw).Atom) (port : (WordRaw).Port) (side : Side) :
    ((PortEquiv) port).1 ∈
        target.incidence.portsAtAtomOnSide ((AtomEquiv) atom).1 side ↔
      port ∈ (WordRaw).portsAtAtomOnSide atom side := by
  rw [target.incidence.mem_portsAtAtomOnSide, (WordRaw).mem_portsAtAtomOnSide,
    definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port,
    definition73OriginalTargetPrefixPortEquiv_side hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port]
  constructor
  · rintro ⟨same, atSide⟩
    exact ⟨(AtomEquiv).injective (Subtype.ext same), atSide⟩
  · rintro ⟨same, atSide⟩
    exact ⟨congrArg (fun a => ((AtomEquiv) a).1) same, atSide⟩

private theorem decodedPort_surjective_at_atom
    (atom : (WordRaw).Atom) (port : target.incidence.Port)
    (atAtom : target.incidence.portAtom port = ((AtomEquiv) atom).1) :
    ∃ wordPort : (WordRaw).Port, ((PortEquiv) wordPort).1 = port := by
  let retained : {p : target.incidence.Port //
      state.2 (target.incidence.portAtom p) < (query : ℝ)} := ⟨port, by
    rw [atAtom]
    exact ((AtomEquiv) atom).2⟩
  exact ⟨(PortEquiv).symm retained,
    congrArg Subtype.val ((PortEquiv).apply_symm_apply retained)⟩

private def decodedWordPresentation {atom : (WordRaw).Atom}
    (presentation : (WordRaw).Definition73AtomBranchPresentation atom) :
    target.incidence.Definition73AtomBranchPresentation ((AtomEquiv) atom).1 where
  bottomFirst := ((PortEquiv) presentation.bottomFirst).1
  bottomSecond := ((PortEquiv) presentation.bottomSecond).1
  topFirst := ((PortEquiv) presentation.topFirst).1
  topSecond := ((PortEquiv) presentation.topSecond).1
  bottomFirst_mem := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query atom presentation.bottomFirst .bottom).mpr
      presentation.bottomFirst_mem
  bottomSecond_mem := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query atom presentation.bottomSecond .bottom).mpr
      presentation.bottomSecond_mem
  topFirst_mem := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query atom presentation.topFirst .top).mpr
      presentation.topFirst_mem
  topSecond_mem := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query atom presentation.topSecond .top).mpr
      presentation.topSecond_mem
  bottomFirst_ne_second same :=
    presentation.bottomFirst_ne_second ((PortEquiv).injective (Subtype.ext same))
  topFirst_ne_second same :=
    presentation.topFirst_ne_second ((PortEquiv).injective (Subtype.ext same))
  first_serial := (definition73OriginalTargetPrefixPortEquiv_serialPair_iff hWF hC firstLayer
    labels presentations tau hepsilon state hregular hD hinjective query atom _ _).mpr
      presentation.first_serial
  second_serial := (definition73OriginalTargetPrefixPortEquiv_serialPair_iff hWF hC firstLayer
    labels presentations tau hepsilon state hregular hD hinjective query atom _ _).mpr
      presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨wordPort, equal⟩ := decodedPort_surjective_at_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query atom port
        ((target.incidence.mem_bottomPortsAt _ _).mp member).1
    have wordMember := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query atom wordPort .bottom).mp
        (equal.symm ▸ member)
    rcases presentation.bottom_exhaustive wordPort wordMember with first | second
    · exact Or.inl (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) first))
    · exact Or.inr (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) second))
  top_exhaustive port member := by
    obtain ⟨wordPort, equal⟩ := decodedPort_surjective_at_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query atom port
        ((target.incidence.mem_topPortsAt _ _).mp member).1
    have wordMember := (decodedPort_mem_side hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query atom wordPort .top).mp
        (equal.symm ▸ member)
    rcases presentation.top_exhaustive wordPort wordMember with first | second
    · exact Or.inl (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) first))
    · exact Or.inr (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) second))

/-- EVERY genuine word presentation satisfies the literal original strict
regular-contact equations. The decoded presentation can differ from the
supplied original one by the proved simultaneous branch swap; no ordered
slot alignment or new target regularity assumption is used. -/
theorem definition73OriginalTargetPrefixWordState_regular
    {atom : (WordRaw).Atom}
    (presentation : (WordRaw).Definition73AtomBranchPresentation atom) :
    WordState ∈ presentation.definition73RegularContactStateSet epsilon := by
  let decoded := decodedWordPresentation hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query presentation
  have sourceRegular : state ∈ decoded.definition73RegularContactStateSet epsilon := by
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      hWF.linePathWellFormed decoded (presentations ((AtomEquiv) atom).1) epsilon]
    exact hregular ((AtomEquiv) atom).1
  have incoming : presentation.incomingPhasePair (WordState).1 =
      decoded.incomingPhasePair state.1 := by
    change ((WordState).1 ((WordRaw).portEdge presentation.bottomFirst),
      (WordState).1 ((WordRaw).portEdge presentation.bottomSecond)) = _
    rw [definition73OriginalTargetPrefixWordState_portEdge hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query presentation.bottomFirst,
      definition73OriginalTargetPrefixWordState_portEdge hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query presentation.bottomSecond]
    rfl
  have outgoing : presentation.outgoingPhasePair (WordState).1 =
      decoded.outgoingPhasePair state.1 := by
    change ((WordState).1 ((WordRaw).portEdge presentation.topFirst),
      (WordState).1 ((WordRaw).portEdge presentation.topSecond)) = _
    rw [definition73OriginalTargetPrefixWordState_portEdge hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query presentation.topFirst,
      definition73OriginalTargetPrefixWordState_portEdge hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query presentation.topSecond]
    rfl
  have kind : (WordRaw).atomKind atom = target.incidence.atomKind ((AtomEquiv) atom).1 :=
    (physicalCollisionWordRawIncidence_isCMolecule Word atom).trans
      (hC ((AtomEquiv) atom).1).symm
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, incoming, outgoing, kind,
    definition73OriginalTargetPrefixWordState_atomTime] using sourceRegular

end

end Boltzmann.Molecule.MoleculeData.WellFormed
