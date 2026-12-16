module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPortEdges
public import Boltzmann.Molecule.AllLineAtomPrefixClassification
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# Actual original-prefix edge forms under explicit original fullness

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.2,
Definitions 3.7--3.8 and 3.17 with its complete Footnote 6 and final
all-O-deletion paragraph, and Definition 8.1(3), printed pages 25--30
and 68.

The SAME actual strict-word port and edge decoders give an explicit
bijection of complete edge-port fibers with the actual all-line prefix.
Only after that literal bijection is proved do we use its cardinality:
the existing full-incidence classification determines the exact edge
form. Original fullness is explicit. Prefix fullness and line paths are
derived, and actual word fullness and line paths are already constructed.

Thus internal bonds stay bonds, cut bonds are free ends, and inherited
ends retain their genuine free status. Every untouched original particle
has its actual synthetic empty prefix edge. The retained-edge consumer
proves the existing Definition 8.1 induced-form relation, not a new form
specification or a supplied alignment premise.

No original-to-word RawIncidenceIso, initial-link erasure, layer or lifespan
identification, uncapped Footnote-6 layer equality, semantic oracle
acceptance or terminal-germ identification is asserted. Initial links
are outside the atom-incidence sub-molecule certificate, not erased.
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
local notation "PortEquiv" => definition73OriginalTargetPrefixPortEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "EdgeEquiv" => definition73OriginalTargetPrefixEdgeEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))
local notation "PrefixRaw" => MoleculeData.allLineAtomPrefixRawIncidence target Selected

private def namedPrefixPortEquiv : (WordRaw).Port ≃ (PrefixRaw).Port := by
  let retained : {port : target.incidence.Port //
      state.2 (target.incidence.portAtom port) < (query : ℝ)} ≃
        RetainedSubmoleculePort target Selected :=
    Equiv.subtypeEquivRight (by
      intro port
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  exact (PortEquiv).trans
    (retained.trans (target.allLineAtomPrefixPortEquivIdentity Selected))

private def namedPrefixEdgeEquiv : (WordRaw).Edge ≃ (PrefixRaw).Edge :=
  (EdgeEquiv).trans (target.allLineAtomPrefixEdgeEquivIdentity Selected)

private theorem namedPrefixPortEquiv_portEdge (port : (WordRaw).Port) :
    (PrefixRaw).portEdge ((namedPrefixPortEquiv hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query) port) =
      (namedPrefixEdgeEquiv hWF hC firstLayer labels presentations tau hepsilon state hregular
        hD hinjective query) ((WordRaw).portEdge port) := by
  change (PrefixRaw).portEdge (target.allLineAtomPrefixPortEquivIdentity Selected _) =
    target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) ((WordRaw).portEdge port))
  rw [target.allLineAtomPrefixRawIncidence_portEdge_naming]
  apply congrArg (target.allLineAtomPrefixEdgeEquivIdentity Selected)
  exact (definition73OriginalTargetPrefixEdgeEquiv_portEdge hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query port).symm

private def namedPrefixEdgePortFiberEquiv (edge : (WordRaw).Edge) :
    {port : (WordRaw).Port // port ∈ (WordRaw).portsOfEdge edge} ≃
      {port : (PrefixRaw).Port // port ∈ (PrefixRaw).portsOfEdge
        ((namedPrefixEdgeEquiv hWF hC firstLayer labels presentations tau hepsilon state
          hregular hD hinjective query) edge)} := by
  refine Equiv.subtypeEquiv
    (namedPrefixPortEquiv hWF hC firstLayer labels presentations tau hepsilon state
      hregular hD hinjective query) ?_
  intro port
  simp only [RawIncidence.mem_portsOfEdge]
  rw [namedPrefixPortEquiv_portEdge hWF hC firstLayer labels presentations tau hepsilon
    state hregular hD hinjective query port]
  exact (namedPrefixEdgeEquiv hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query).injective.eq_iff.symm

/-- The SAME actual edge decoder preserves the exact derived prefix form.
Original fullness excludes inherited fixed ends; no status is retagged. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_edgeForm
    (hfull : target.IsFull) (edge : (WordRaw).Edge) :
    (WordRaw).edgeForm edge =
      target.allLineAtomPrefixEdgeForm Selected ((EdgeEquiv) edge) := by
  have closed : ∀ {ancestor descendant : target.incidence.Atom}, ancestor ∈ Selected →
      target.incidence.IsDescendant descendant ancestor → descendant ∈ Selected := by
    intro ancestor descendant retained related
    have before : state.2 ancestor < (query : ℝ) :=
      (Finset.mem_filter.mp retained).2
    have descendantBefore : state.2 descendant < (query : ℝ) := by
      rcases (target.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp
          related with rfl | precedes
      · exact before
      · exact (definition73RealAssociatedTimeDomain_time_lt_of_precedes hD precedes).trans before
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, descendantBefore⟩
  have prefixPath := target.allLineAtomPrefixRawIncidence_linePathWellFormed
    hWF Selected closed
  have prefixFull : (PrefixRaw).IsFull :=
    target.allLineAtomPrefixOriginalBoundsMolecule_isFull hWF Selected closed hfull
  have portsCard : ((WordRaw).portsOfEdge edge).card =
      ((PrefixRaw).portsOfEdge
        ((namedPrefixEdgeEquiv hWF hC firstLayer labels presentations tau hepsilon state
          hregular hD hinjective query) edge)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr
      (namedPrefixEdgePortFiberEquiv hWF hC firstLayer labels presentations tau hepsilon state
        hregular hD hinjective query edge)
  have forms := RawIncidence.LinePathWellFormed.edgeForm_eq_of_ports_card_eq_of_full
    prefixPath (physicalCollisionWordRawIncidence_linePathWellFormed Word)
    prefixFull (physicalCollisionWordRawIncidence_isFull Word)
    ((namedPrefixEdgeEquiv hWF hC firstLayer labels presentations tau hepsilon state hregular
      hD hinjective query) edge) edge portsCard
  change (WordRaw).edgeForm edge = (PrefixRaw).edgeForm
    (target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge)) at forms
  exact forms.trans (target.allLineAtomPrefixRawIncidence_edgeForm_naming
    Selected ((EdgeEquiv) edge))

/-- Each retained ORIGINAL edge has exactly the printed induced form at
its inverse actual word edge. Synthetic empty lines are outside this
atom-incident carrier, exactly as in `AtomSubmoleculeRealization`. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_inducedEdgeForm
    (hfull : target.IsFull) (retained : RetainedSubmoleculeEdge target Selected) :
    AtomSubmoleculeInducedEdgeForm target Selected retained.1
      ((WordRaw).edgeForm ((EdgeEquiv).symm (Sum.inl retained))) := by
  rw [definition73OriginalTargetPrefixEdgeEquiv_edgeForm hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query hfull,
    Equiv.apply_symm_apply]
  exact target.allLineAtomPrefixEdgeForm_retained Selected retained

end

end Boltzmann.Molecule.MoleculeData.WellFormed
