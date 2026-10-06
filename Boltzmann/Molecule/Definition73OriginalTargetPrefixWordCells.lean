module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixWordState
public import Boltzmann.Molecule.AllLineAtomPrefixHistoryFreeContinuation
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.HardSphere.PhysicalCollisionWordActualStructure

/-!
# Exact cells and assembly of the original target's actual strict word

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and
3.17 with its complete Footnote 6, Definition 7.3 and Remark 7.4(1),
printed pages 25--30 and 64--65.

The actual word state retains strict parent order and injective atom
times. The SAME complete atom, port and edge decoders transport both
side-incidence predicates, hence each entire incoming-convention edge
time cell, to the actual all-line prefix. This is exact set equality,
including terminal incoming endpoints and synthetic empty-line cells.

At every nonnegative time, the unique owned word edge cell and the SAME
prefix edge cell read the SAME pulled-back phase. Literal physical owner
equality proves equality of the complete assemblies on every original
particle. The existing prefix-history theorem then identifies the word
assembly with the actual closed history's incoming free continuation.

No phase, incidence, order, cell or trajectory alignment is assumed.
Original first layer one, C-kind, full regular state, whole D and
injective source clocks stay explicit. No fullness or one-layer upper
bound is added. The equality does not execute a query-time collision or
identify the original unrestricted future, and is not a prescribed
reduction, shortened-layer, initial-link or semantic-oracle theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem edgeTimeCell_eq_of_exact_decoders
    {source target : RawIncidence}
    (atoms : source.Atom ≃ target.Atom) (ports : source.Port ≃ target.Port)
    (edges : source.Edge ≃ target.Edge)
    (portAtom : ∀ port, target.portAtom (ports port) = atoms (source.portAtom port))
    (portSide : ∀ port, target.portSide (ports port) = source.portSide port)
    (portEdge : ∀ port, target.portEdge (ports port) = edges (source.portEdge port))
    (sourceTimes : Definition73RealAtomTimes source)
    (targetTimes : Definition73RealAtomTimes target)
    (times : ∀ atom, targetTimes (atoms atom) = sourceTimes atom)
    (edge : source.Edge) :
    definition73EdgeTimeCell sourceTimes edge =
      definition73EdgeTimeCell targetTimes (edges edge) := by
  have incidence (atom : source.Atom) (side : Side) :
      target.EdgeAtAtomOnSide (atoms atom) side (edges edge) ↔
        source.EdgeAtAtomOnSide atom side edge := by
    rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
    constructor
    · rintro ⟨port, atAtom, atSide, atEdge⟩
      obtain ⟨port, rfl⟩ := ports.surjective port
      exact ⟨port, atoms.injective ((portAtom port).symm.trans atAtom),
        (portSide port).symm.trans atSide,
        edges.injective ((portEdge port).symm.trans atEdge)⟩
    · rintro ⟨port, atAtom, atSide, atEdge⟩
      exact ⟨ports port, (portAtom port).trans (congrArg atoms atAtom),
        (portSide port).trans atSide, (portEdge port).trans (congrArg edges atEdge)⟩
  ext time
  constructor
  · rintro ⟨lower, upper⟩
    constructor
    · intro atom atTop
      obtain ⟨atom, rfl⟩ := atoms.surjective atom
      rw [times]
      exact lower atom ((incidence atom .top).mp atTop)
    · intro atom atBottom
      obtain ⟨atom, rfl⟩ := atoms.surjective atom
      rw [times]
      exact upper atom ((incidence atom .bottom).mp atBottom)
  · rintro ⟨lower, upper⟩
    constructor
    · intro atom atTop
      rw [← times atom]
      exact lower (atoms atom) ((incidence atom .top).mpr atTop)
    · intro atom atBottom
      rw [← times atom]
      exact upper (atoms atom) ((incidence atom .bottom).mpr atBottom)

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
local notation "PrefixRaw" => MoleculeData.allLineAtomPrefixRawIncidence target Selected
local notation "PrefixState" =>
  MoleculeData.allLineAtomPrefixRealAssociatedState target hWF Selected state
local notation "WordState" => definition73OriginalTargetPrefixWordState
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query

/-- Actual parent clocks have the original strict descendant-before-ancestor
order; no total-order or target-order premise is supplied. -/
theorem definition73OriginalTargetPrefixWordState_parent_time
    (parent child : (WordRaw).Atom) (related : (WordRaw).Parent parent child) :
    (WordState).2 child < (WordState).2 parent := by
  rw [definition73OriginalTargetPrefixWordState_collisionTime hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query child,
    definition73OriginalTargetPrefixWordState_collisionTime hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query parent]
  exact (Regular).strictPastCollisionWordAtomTime_lt_of_parent parent child related

/-- The SAME injective original clocks restrict through the actual atom
equivalence. Repeated physical collision pairs are not identified. -/
theorem definition73OriginalTargetPrefixWordState_time_injective :
    Function.Injective (WordState).2 := by
  intro first second equal
  apply (AtomEquiv).injective
  apply Subtype.ext
  exact hinjective equal

/-- The entire word edge-time cell equals the cell of its SAME actual
all-line prefix edge, including both side inequalities and empty lines. -/
theorem definition73OriginalTargetPrefixWordState_edgeTimeCell
    (edge : (WordRaw).Edge) :
    definition73EdgeTimeCell (WordState).2 edge =
      definition73EdgeTimeCell (PrefixState).2
        (target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge)) := by
  let atoms : (WordRaw).Atom ≃ (PrefixRaw).Atom :=
    ((AtomEquiv).trans (Equiv.subtypeEquivRight (by
      intro atom
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]))).trans
        (target.allLineAtomPrefixAtomEquivIdentity Selected)
  let ports : (WordRaw).Port ≃ (PrefixRaw).Port :=
    ((PortEquiv).trans (Equiv.subtypeEquivRight (by
      intro port
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]))).trans
        (target.allLineAtomPrefixPortEquivIdentity Selected)
  let edges : (WordRaw).Edge ≃ (PrefixRaw).Edge :=
    (EdgeEquiv).trans (target.allLineAtomPrefixEdgeEquivIdentity Selected)
  apply edgeTimeCell_eq_of_exact_decoders atoms ports edges
    (sourceTimes := (WordState).2) (targetTimes := (PrefixState).2)
  · intro port
    change (PrefixRaw).portAtom (target.allLineAtomPrefixPortEquivIdentity Selected _) =
      target.allLineAtomPrefixAtomEquivIdentity Selected _
    rw [target.allLineAtomPrefixRawIncidence_portAtom_naming]
    apply congrArg (target.allLineAtomPrefixAtomEquivIdentity Selected)
    apply Subtype.ext
    exact definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port
  · intro port
    change (PrefixRaw).portSide (target.allLineAtomPrefixPortEquivIdentity Selected _) = _
    rw [target.allLineAtomPrefixRawIncidence_portSide_naming]
    exact definition73OriginalTargetPrefixPortEquiv_side hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port
  · intro port
    change (PrefixRaw).portEdge (target.allLineAtomPrefixPortEquivIdentity Selected _) =
      target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) ((WordRaw).portEdge port))
    rw [target.allLineAtomPrefixRawIncidence_portEdge_naming]
    apply congrArg (target.allLineAtomPrefixEdgeEquivIdentity Selected)
    exact (definition73OriginalTargetPrefixEdgeEquiv_portEdge hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port).symm
  · intro atom
    change (PrefixState).2 (target.allLineAtomPrefixAtomEquivIdentity Selected _) =
      state.2 ((AtomEquiv) atom).1
    exact target.allLineAtomPrefixRealAssociatedState_atomTime hWF Selected state _

/-- The actual word assembles to the original CLOSED history's incoming
free continuation at EVERY nonnegative time and on EVERY physical line.
Both assemblies read the SAME edge phase on its exactly transported cell;
no target/source trajectory equality or future-flight premise is supplied. -/
theorem definition73OriginalTargetPrefixWordState_assembledTrajectory_eq_historyFreeContinuation :
    (physicalCollisionWordRawIncidence_linePathWellFormed Word).definition73AssembledTrajectory
        (Regular).strictPastCollisionWordLineLabeling (WordState).1 (WordState).2 =
      historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2)
        query) := by
  have closed : ∀ {ancestor descendant : target.incidence.Atom}, ancestor ∈ Selected →
      target.incidence.IsDescendant descendant ancestor → descendant ∈ Selected := by
    intro ancestor descendant retained related
    have before : state.2 ancestor < (query : ℝ) := (Finset.mem_filter.mp retained).2
    have descendantBefore : state.2 descendant < (query : ℝ) := by
      rcases (target.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp
          related with rfl | precedes
      · exact before
      · exact (definition73RealAssociatedTimeDomain_time_lt_of_precedes hD precedes).trans before
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, descendantBefore⟩
  let wordPath := physicalCollisionWordRawIncidence_linePathWellFormed Word
  let prefixPath := target.allLineAtomPrefixRawIncidence_linePathWellFormed hWF Selected closed
  have wordOrder : ∀ parent child, (WordRaw).Parent parent child →
      (WordState).2 child < (WordState).2 parent :=
    definition73OriginalTargetPrefixWordState_parent_time hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query
  have prefixOrder : ∀ parent child, (PrefixRaw).Parent parent child →
      (PrefixState).2 child < (PrefixState).2 parent := by
    intro parent child related
    exact hD.2 _ _ (target.allLineAtomPrefixRawIncidence_parent_decode Selected parent child related)
  have assembly : wordPath.definition73AssembledTrajectory
      (Regular).strictPastCollisionWordLineLabeling (WordState).1 (WordState).2 =
        target.allLineAtomPrefixAssembledTrajectory hWF Selected closed labels state := by
    funext time particle
    obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
      wordPath.existsUnique_edge_mem_definition73EdgeTimeCell (WordState).2 wordOrder
        (physicalCollisionWordLineEquivIdentity Word particle) time
    let prefixEdge := target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge)
    have prefixCell : time ∈ definition73EdgeTimeCell (PrefixState).2 prefixEdge := by
      change time ∈ definition73EdgeTimeCell (PrefixState).2
        (target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge))
      rw [← definition73OriginalTargetPrefixWordState_edgeTimeCell hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query edge]
      exact cell
    have physicalOwner : labels ((PrefixRaw).lineOfEdge prefixEdge) = particle := by
      change labels ((PrefixRaw).lineOfEdge
        (target.allLineAtomPrefixEdgeEquivIdentity Selected ((EdgeEquiv) edge))) = particle
      rw [target.allLineAtomPrefixRawIncidence_lineOfEdge_naming,
        definition73OriginalTargetPrefixEdgeEquiv_physicalOwner hWF hC firstLayer labels
          presentations tau hepsilon state hregular hD hinjective query edge,
        owner, Equiv.symm_apply_apply]
    have wordReader := wordPath.definition73AssembledTrajectory_of_mem_edgeTimeCell
      (Regular).strictPastCollisionWordLineLabeling (WordState).1 (WordState).2
      wordOrder edge time cell
    rw [owner, (Regular).strictPastCollisionWordLineLabeling_naming] at wordReader
    have prefixReader := prefixPath.definition73AssembledTrajectory_of_mem_edgeTimeCell
      labels (PrefixState).1 (PrefixState).2 prefixOrder prefixEdge time prefixCell
    exact wordReader.trans (prefixReader.symm.trans
      (congrArg (fun p : Fin target.incidence.lineCount =>
        prefixPath.definition73AssembledTrajectory labels (PrefixState).1 (PrefixState).2 time p)
        physicalOwner))
  exact assembly.trans
    (target.allLineAtomPrefixAssembledTrajectory_eq_historyFreeContinuation hWF Selected closed
      labels state query (by
        intro atom
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]))

end

end Boltzmann.Molecule.MoleculeData.WellFormed
