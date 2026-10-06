module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPorts
public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.PhysicalCollisionWordLinePath
public import Mathlib.Data.List.Sort

/-!
# Exact original per-line chronology of the actual strict collision word

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5,
3.7--3.8 and 3.17 with its COMPLETE Footnote 6 and final all-O-deletion
paragraph, and Definition 8.1(3), printed pages 26--30 and 68.

The ORIGINAL well-formed C-target, its regular whole-domain state and
injective real clocks determine the actual strict collision word. On each
original line, its actual sorted touches decode to EXACTLY the original
atoms before the query. The literal original-port equivalence proves both
directions of incidence coverage, including lines with no retained atom.

Strict-domain parent inequalities derive descendant closure of the cutoff.
The existing genuine original prefix traversal consequently exists on
each touched line, with its complete retained original edge fiber. Its
atom list is proved equal to the decoded touch list: both are strictly
ordered by the SAME original real clocks and have the same full carrier.
No list alignment, source-word bijection, count matching or supplied
prefix traversal is assumed. Repeated physical pairs stay distinct events.

The cutoff remains strict, so a query-time atom is omitted. Untouched
lines are accounted for by the first theorem, not given fictitious
nonempty traversals. No edge equivalence, inherited fixed/free status
identification, original initial-link erasure, RawIncidenceIso, layer
unclipping, governing-oracle acceptance or terminal-germ claim is made.
The original target may be the supplied all-O-deleted target as in C1597;
it is never replaced by the independently constructed word molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem word_atomOnLine_iff_touch {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (event : Fin word.length) (particle : Fin N) :
    (physicalCollisionWordRawIncidence word).AtomOnLine
        (physicalCollisionWordAtomEquivIdentity word event)
        (physicalCollisionWordLineEquivIdentity word particle) ↔
      event ∈ physicalCollisionWordTouches word particle := by
  constructor
  · rintro ⟨port, atAtom, owner⟩
    obtain ⟨⟨actualEvent, slot, side⟩, rfl⟩ :=
      (physicalCollisionWordPortEquivIdentity word).surjective port
    rw [physicalCollisionWordRawIncidence_portAtom_naming] at atAtom
    have events : actualEvent = event :=
      (physicalCollisionWordAtomEquivIdentity word).injective atAtom
    subst actualEvent
    rw [physicalCollisionWordRawIncidence_port_owner] at owner
    have participant := (physicalCollisionWordLineEquivIdentity word).injective owner
    simp only [physicalCollisionWordTouches, Finset.mem_filter, Finset.mem_univ, true_and]
    cases slot
    · exact Or.inl participant
    · exact Or.inr participant
  · intro member
    have slotExists : ∃ slot : Bool,
        physicalCollisionWordParticipant word event slot = particle := by
      rcases (Finset.mem_filter.mp member).2 with first | second
      · exact ⟨false, first⟩
      · exact ⟨true, second⟩
    obtain ⟨slot, owner⟩ := slotExists
    refine ⟨physicalCollisionWordPortEquivIdentity word (event, slot, .bottom),
      physicalCollisionWordRawIncidence_portAtom_naming word _, ?_⟩
    rw [physicalCollisionWordRawIncidence_port_owner, owner]

private theorem traversal_clockList_pairwise {raw : RawIncidence}
    {incoming top : raw.Edge} {start : raw.Atom}
    (walk : raw.LineTraversal incoming start top) (times : raw.Atom → ℝ)
    (ordered : ∀ parent child, raw.Parent parent child → times child < times parent) :
    (walk.atoms.map times).Pairwise (· < ·) := by
  apply List.isChain_iff_pairwise.mp
  rw [List.isChain_map]
  exact walk.atoms_isChain_child.imp (fun child parent related =>
    ordered parent child related)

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

private theorem original_atomOnLine_iff (atom : (WordRaw).Atom)
    (line : target.incidence.Line) :
    target.incidence.AtomOnLine ((AtomEquiv) atom).1 line ↔
      (WordRaw).AtomOnLine atom
        (physicalCollisionWordLineEquivIdentity Word (labels line)) := by
  constructor
  · rintro ⟨port, atAtom, owner⟩
    let retainedPort : {port : target.incidence.Port //
        state.2 (target.incidence.portAtom port) < (query : ℝ)} :=
      ⟨port, by rw [atAtom]; exact ((AtomEquiv) atom).2⟩
    obtain ⟨wordPort, mapped⟩ := (PortEquiv).surjective retainedPort
    have decoded : ((PortEquiv) wordPort).1 = port := congrArg Subtype.val mapped
    have atomReader := definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query wordPort
    have sameAtom : (WordRaw).portAtom wordPort = atom := by
      apply (AtomEquiv).injective
      apply Subtype.ext
      exact atomReader.symm.trans
        ((congrArg target.incidence.portAtom decoded).trans atAtom)
    have ownerReader := definition73OriginalTargetPrefixPortEquiv_physicalOwner
      hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
        wordPort
    have physicalOwner : (physicalCollisionWordLineEquivIdentity Word).symm
        ((WordRaw).lineOfEdge ((WordRaw).portEdge wordPort)) = labels line :=
      ownerReader.symm.trans (congrArg labels
        ((congrArg (fun sourcePort => target.incidence.lineOfEdge
          (target.incidence.portEdge sourcePort)) decoded).trans owner))
    refine ⟨wordPort, sameAtom, ?_⟩
    calc
      _ = physicalCollisionWordLineEquivIdentity Word
          ((physicalCollisionWordLineEquivIdentity Word).symm
            ((WordRaw).lineOfEdge ((WordRaw).portEdge wordPort))) :=
        ((physicalCollisionWordLineEquivIdentity Word).apply_symm_apply _).symm
      _ = _ := congrArg (physicalCollisionWordLineEquivIdentity Word) physicalOwner
  · rintro ⟨port, atAtom, owner⟩
    refine ⟨((PortEquiv) port).1, ?_, ?_⟩
    · exact (definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query port).trans
          (congrArg (fun wordAtom => ((AtomEquiv) wordAtom).1) atAtom)
    · apply labels.injective
      calc
        _ = (physicalCollisionWordLineEquivIdentity Word).symm
            ((WordRaw).lineOfEdge ((WordRaw).portEdge port)) :=
          definition73OriginalTargetPrefixPortEquiv_physicalOwner hWF hC firstLayer labels
            presentations tau hepsilon state hregular hD hinjective query port
        _ = labels line := by
          rw [owner]
          exact (physicalCollisionWordLineEquivIdentity Word).symm_apply_apply _

/-- On EVERY original line, actual word touches decode to exactly the
original strict-past atom fiber. This also covers the empty touch list. -/
theorem definition73OriginalTargetPrefixTouchAtoms_mem_iff
    (line : target.incidence.Line) (atom : target.incidence.Atom) :
    atom ∈ List.ofFn (fun index : Fin (physicalCollisionWordTouchCount Word (labels line)) =>
      ((AtomEquiv) (physicalCollisionWordTouchAtom Word (labels line) index)).1) ↔
        state.2 atom < (query : ℝ) ∧ target.incidence.AtomOnLine atom line := by
  rw [List.mem_ofFn']
  constructor
  · rintro ⟨index, rfl⟩
    refine ⟨((AtomEquiv) (physicalCollisionWordTouchAtom Word (labels line) index)).2, ?_⟩
    apply (original_atomOnLine_iff hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query _ line).mpr
    exact (word_atomOnLine_iff_touch Word
      (physicalCollisionWordTouchEvent Word (labels line) index) (labels line)).mpr
        (physicalCollisionWordTouchEvent_mem Word (labels line) index)
  · rintro ⟨before, onLine⟩
    let retained : {atom : target.incidence.Atom // state.2 atom < (query : ℝ)} :=
      ⟨atom, before⟩
    let event : Fin (Word).length :=
      (physicalCollisionWordAtomEquivIdentity Word).symm ((AtomEquiv).symm retained)
    have decoded : ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1 =
        atom := by
      simp only [event, Equiv.apply_symm_apply, retained]
    have wordOnLine : (WordRaw).AtomOnLine
        (physicalCollisionWordAtomEquivIdentity Word event)
        (physicalCollisionWordLineEquivIdentity Word (labels line)) := by
      apply (original_atomOnLine_iff hWF hC firstLayer labels presentations tau hepsilon
        state hregular hD hinjective query _ line).mp
      rw [decoded]
      exact onLine
    have member := (word_atomOnLine_iff_touch Word event (labels line)).mp wordOnLine
    let index : Fin (physicalCollisionWordTouchCount Word (labels line)) :=
      ((physicalCollisionWordTouches Word (labels line)).orderIsoOfFin rfl).symm
        ⟨event, member⟩
    have eventReader : physicalCollisionWordTouchEvent Word (labels line) index = event :=
      congrArg Subtype.val
        (((physicalCollisionWordTouches Word (labels line)).orderIsoOfFin rfl).apply_symm_apply
          ⟨event, member⟩)
    refine ⟨index, ?_⟩
    change ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word
      (physicalCollisionWordTouchEvent Word (labels line) index))).1 = atom
    rw [eventReader]
    exact decoded

private theorem decoded_touch_clockList_pairwise (line : target.incidence.Line) :
    ((List.ofFn (fun index : Fin (physicalCollisionWordTouchCount Word (labels line)) =>
      ((AtomEquiv) (physicalCollisionWordTouchAtom Word (labels line) index)).1)).map
        state.2).Pairwise (· < ·) := by
  rw [List.map_ofFn]
  apply List.pairwise_ofFn.mpr
  intro first second less
  dsimp only [Function.comp_apply]
  rw [definition73OriginalTargetPrefixAtomEquiv_time hWF hC firstLayer labels presentations
      tau hepsilon state hregular hD hinjective query,
    definition73OriginalTargetPrefixAtomEquiv_time hWF hC firstLayer labels presentations
      tau hepsilon state hregular hD hinjective query]
  simp only [RegularTrajectoryOn.strictPastCollisionWordAtomTime,
    physicalCollisionWordTouchAtom, Equiv.symm_apply_apply]
  exact (Regular).strictMono_strictPastCollisionTime (show
    Fin.cast (Regular).strictPastCollisionOrderedPairs_length
        (physicalCollisionWordTouchEvent Word (labels line) first) <
      Fin.cast (Regular).strictPastCollisionOrderedPairs_length
        (physicalCollisionWordTouchEvent Word (labels line) second) from
    physicalCollisionWordTouchEvent_strictMono Word (labels line) less)

/-- Every touched original line has its genuine source prefix, with exact
retained atom/edge fibers and the SAME chronological decoded touch list.
Strict-past descendant closure and list agreement are conclusions of the
original whole-domain state, not new compatibility hypotheses. -/
theorem exists_definition73OriginalTargetPrefixLineChronology
    (line : target.incidence.Line)
    (intersects : target.incidence.LineIntersectsAtomSet
      (Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))) line) :
    ∃ (start : target.incidence.Atom) (upper : target.incidence.Edge)
        (initial : target.incidence.LineTraversal
          (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1 start upper),
      initial.edges.Nodup ∧ initial.atoms.Nodup ∧
        target.incidence.lineOfEdge upper = line ∧
        (∀ atom : target.incidence.Atom, atom ∈ initial.atoms ↔
          state.2 atom < (query : ℝ) ∧ target.incidence.AtomOnLine atom line) ∧
        (∀ edge : target.incidence.Edge, edge ∈ initial.edges ↔
          target.incidence.lineOfEdge edge = line ∧ EdgeMeetsAtomSubmolecule target
            (Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))) edge) ∧
        initial.atoms = List.ofFn
          (fun index : Fin (physicalCollisionWordTouchCount Word (labels line)) =>
            ((AtomEquiv) (physicalCollisionWordTouchAtom Word (labels line) index)).1) := by
  let selected : AtomSubmolecule target :=
    Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))
  have membership (atom : target.incidence.Atom) :
      atom ∈ selected ↔ state.2 atom < (query : ℝ) := by
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  have closed : ∀ {ancestor descendant : target.incidence.Atom}, ancestor ∈ selected →
      target.incidence.IsDescendant descendant ancestor → descendant ∈ selected := by
    intro ancestor descendant retained related
    rcases (target.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp
        related with rfl | precedes
    · exact retained
    · exact (membership descendant).mpr
        ((definition73RealAssociatedTimeDomain_time_lt_of_precedes hD precedes).trans
          ((membership ancestor).mp retained))
  obtain ⟨start, upper, initial, edgesNodup, atomsNodup, upperOwner, atomFiber, edgeFiber⟩ :=
    hWF.linePathWellFormed.exists_descendantClosed_linePrefix selected closed line intersects
  have actualAtomFiber (atom : target.incidence.Atom) : atom ∈ initial.atoms ↔
      state.2 atom < (query : ℝ) ∧ target.incidence.AtomOnLine atom line := by
    rw [atomFiber, membership]
  refine ⟨start, upper, initial, edgesNodup, atomsNodup, upperOwner,
    actualAtomFiber, edgeFiber, ?_⟩
  apply (List.map_injective_iff.mpr hinjective)
  apply (traversal_clockList_pairwise initial state.2 hD.2).eq_of_mem_iff
    (decoded_touch_clockList_pairwise hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query line)
  intro time
  simp only [List.mem_map]
  constructor
  · rintro ⟨atom, member, clock⟩
    exact ⟨atom, (definition73OriginalTargetPrefixTouchAtoms_mem_iff hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query line atom).mpr
        ((actualAtomFiber atom).mp member), clock⟩
  · rintro ⟨atom, member, clock⟩
    exact ⟨atom, (actualAtomFiber atom).mpr
      ((definition73OriginalTargetPrefixTouchAtoms_mem_iff hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query line atom).mp member),
      clock⟩

end

end Boltzmann.Molecule.MoleculeData.WellFormed
