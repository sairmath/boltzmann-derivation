module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixAtomLayers

/-!
# Literal original-target ports and all physical lines of a strict prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(2), (5),
Definitions 3.7--3.8 and 3.17, including its COMPLETE Footnote 6 and
final all-O-deletion paragraph, printed pages 25--30.

The original well-formed C-target and its complete regular state determine
the actual strict chronological collision word. Its raw ports are equivalent
to ALL original raw ports at atoms strictly before the query. The SAME
proved original atom decoder, literal Side and normalized physical owner
characterize the map. A genuine original four-port presentation supplies
existence and uniqueness, including its actual serial pairing. Ordered
physical collision witnesses may swap their two slots: only the proved
unordered pair equality is used. Repeated pairs remain distinct events.

The all-line equivalence retains every physical particle, including lines
with no retained events. No fullness, edge correspondence, fixed/free-end
identification, initial-link erasure, RawIncidenceIso, uncapped layer
equality, semantic oracle acceptance or terminal-germ claim is made. In
particular, two word ports sharing a bond have NOT yet been proved to map
to the same original edge. The strict cutoff and C1597's Footnote-6 capped
layer interpretation remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem presentation_owner_mem {M : RawIncidence}
    (labels : NormalizedLineLabeling M) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (port : M.Port) (atAtom : M.portAtom port = atom) :
    labels (M.lineOfEdge (M.portEdge port)) ∈
      Sym2.mk (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))) := by
  rw [Sym2.mem_iff]
  cases side : M.portSide port with
  | bottom =>
      rcases presentation.bottom_exhaustive port
        ((M.mem_bottomPortsAt atom port).mpr ⟨atAtom, side⟩) with first | second
      · exact Or.inl (congrArg (fun p => labels (M.lineOfEdge (M.portEdge p))) first)
      · exact Or.inr (congrArg (fun p => labels (M.lineOfEdge (M.portEdge p))) second)
  | top =>
      rcases presentation.top_exhaustive port
        ((M.mem_topPortsAt atom port).mpr ⟨atAtom, side⟩) with first | second
      · exact Or.inl ((congrArg (fun p => labels (M.lineOfEdge (M.portEdge p))) first).trans
          (congrArg labels presentation.first_serial.2.2).symm)
      · exact Or.inr ((congrArg (fun p => labels (M.lineOfEdge (M.portEdge p))) second).trans
          (congrArg labels presentation.second_serial.2.2).symm)

private theorem presentation_port_exists {M : RawIncidence}
    (labels : NormalizedLineLabeling M) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (particle : Fin M.lineCount)
    (member : particle ∈
      Sym2.mk (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)))) :
    ∃ port : M.Port, M.portAtom port = atom ∧ M.portSide port = side ∧
      labels (M.lineOfEdge (M.portEdge port)) = particle := by
  rw [Sym2.mem_iff] at member
  cases side with
  | bottom =>
      rcases member with first | second
      · exact ⟨presentation.bottomFirst,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomFirst_mem).1,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomFirst_mem).2, first.symm⟩
      · exact ⟨presentation.bottomSecond,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomSecond_mem).1,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomSecond_mem).2, second.symm⟩
  | top =>
      rcases member with first | second
      · exact ⟨presentation.topFirst,
          ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).1,
          ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).2,
          (congrArg labels presentation.first_serial.2.2).symm.trans first.symm⟩
      · exact ⟨presentation.topSecond,
          ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).1,
          ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).2,
          (congrArg labels presentation.second_serial.2.2).symm.trans second.symm⟩

private theorem presentation_port_unique {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (first second : M.Port) (firstAtom : M.portAtom first = atom)
    (secondAtom : M.portAtom second = atom)
    (sameSide : M.portSide first = M.portSide second)
    (sameOwner : labels (M.lineOfEdge (M.portEdge first)) =
      labels (M.lineOfEdge (M.portEdge second))) : first = second := by
  have distinct := hpath.definition73AssembledTrajectory_presentation_labels_ne
    labels presentation
  have topDistinct : labels (M.lineOfEdge (M.portEdge presentation.topFirst)) ≠
      labels (M.lineOfEdge (M.portEdge presentation.topSecond)) := by
    intro equal
    exact distinct ((congrArg labels presentation.first_serial.2.2).trans
      (equal.trans (congrArg labels presentation.second_serial.2.2).symm))
  cases side : M.portSide first with
  | bottom =>
      rcases presentation.bottom_exhaustive first
        ((M.mem_bottomPortsAt atom first).mpr ⟨firstAtom, side⟩) with hfirst | hfirst <;>
        rcases presentation.bottom_exhaustive second
          ((M.mem_bottomPortsAt atom second).mpr
            ⟨secondAtom, sameSide.symm.trans side⟩) with hsecond | hsecond
      · exact hfirst.trans hsecond.symm
      · exact (distinct (by simpa only [hfirst, hsecond] using sameOwner)).elim
      · exact (distinct (by simpa only [hfirst, hsecond] using sameOwner.symm)).elim
      · exact hfirst.trans hsecond.symm
  | top =>
      rcases presentation.top_exhaustive first
        ((M.mem_topPortsAt atom first).mpr ⟨firstAtom, side⟩) with hfirst | hfirst <;>
        rcases presentation.top_exhaustive second
          ((M.mem_topPortsAt atom second).mpr
            ⟨secondAtom, sameSide.symm.trans side⟩) with hsecond | hsecond
      · exact hfirst.trans hsecond.symm
      · exact (topDistinct (by simpa only [hfirst, hsecond] using sameOwner)).elim
      · exact (topDistinct (by simpa only [hfirst, hsecond] using sameOwner.symm)).elim
      · exact hfirst.trans hsecond.symm

private theorem word_port_unique {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (first second : (physicalCollisionWordRawIncidence word).Port)
    (sameAtom : (physicalCollisionWordRawIncidence word).portAtom first =
      (physicalCollisionWordRawIncidence word).portAtom second)
    (sameSide : (physicalCollisionWordRawIncidence word).portSide first =
      (physicalCollisionWordRawIncidence word).portSide second)
    (sameOwner : (physicalCollisionWordLineEquivIdentity word).symm
        ((physicalCollisionWordRawIncidence word).lineOfEdge
          ((physicalCollisionWordRawIncidence word).portEdge first)) =
      (physicalCollisionWordLineEquivIdentity word).symm
        ((physicalCollisionWordRawIncidence word).lineOfEdge
          ((physicalCollisionWordRawIncidence word).portEdge second))) : first = second := by
  obtain ⟨⟨firstEvent, firstSlot, firstSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective first
  obtain ⟨⟨secondEvent, secondSlot, secondSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective second
  simp only [physicalCollisionWordRawIncidence_portAtom_naming] at sameAtom
  have events := (physicalCollisionWordAtomEquivIdentity word).injective sameAtom
  subst secondEvent
  simp only [physicalCollisionWordRawIncidence_portSide_naming] at sameSide
  subst secondSide
  simp only [physicalCollisionWordRawIncidence_port_owner,
    Equiv.symm_apply_apply] at sameOwner
  cases firstSlot <;> cases secondSlot
  · rfl
  · exact (physicalCollisionWordParticipant_distinct word firstEvent sameOwner).elim
  · exact (physicalCollisionWordParticipant_distinct word firstEvent sameOwner.symm).elim
  · rfl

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

include hC firstLayer tau in
private theorem original_atom_pair (event : Fin (Word).length) :
    Sym2.mk (physicalCollisionWordParticipant Word event false)
      (physicalCollisionWordParticipant Word event true) =
    Sym2.mk
      (labels (target.incidence.lineOfEdge (target.incidence.portEdge
        (presentations ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1).bottomFirst)))
      (labels (target.incidence.lineOfEdge (target.incidence.portEdge
        (presentations ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1).bottomSecond))) := by
  have decoded :
      ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1 =
        ((hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
          labels presentations hepsilon state hregular hD.2 hinjective query)
            (Fin.cast (Regular).strictPastCollisionOrderedPairs_length event)).1.1 := by
    change ((hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular hD.2 hinjective query)
        (Fin.cast (Regular).strictPastCollisionOrderedPairs_length
          ((physicalCollisionWordAtomEquivIdentity Word).symm
            (physicalCollisionWordAtomEquivIdentity Word event)))).1.1 = _
    rw [Equiv.symm_apply_apply]
  rw [decoded]
  exact hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_orderedPairs_get
    labels presentations hepsilon state hregular hD.2 hinjective query event

private theorem original_port_exists (port : (WordRaw).Port) :
    ∃ sourcePort : target.incidence.Port,
      target.incidence.portAtom sourcePort = ((AtomEquiv) ((WordRaw).portAtom port)).1 ∧
      target.incidence.portSide sourcePort = (WordRaw).portSide port ∧
      labels (target.incidence.lineOfEdge (target.incidence.portEdge sourcePort)) =
        (physicalCollisionWordLineEquivIdentity Word).symm
          ((WordRaw).lineOfEdge ((WordRaw).portEdge port)) := by
  obtain ⟨⟨event, slot, side⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity Word).surjective port
  simp only [physicalCollisionWordRawIncidence_portAtom_naming,
    physicalCollisionWordRawIncidence_portSide_naming,
    physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply]
  apply presentation_port_exists labels
    (presentations ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1)
  rw [← original_atom_pair hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query event]
  cases slot
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

private def originalPort (port : (WordRaw).Port) :
    {port : target.incidence.Port // state.2 (target.incidence.portAtom port) < (query : ℝ)} :=
  ⟨Classical.choose (original_port_exists hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query port), by
    rw [(Classical.choose_spec (original_port_exists hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query port)).1]
    exact ((AtomEquiv) ((WordRaw).portAtom port)).2⟩

private theorem originalPort_spec (port : (WordRaw).Port) :
    target.incidence.portAtom (originalPort hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query port).1 =
        ((AtomEquiv) ((WordRaw).portAtom port)).1 ∧
      target.incidence.portSide (originalPort hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query port).1 = (WordRaw).portSide port ∧
      labels (target.incidence.lineOfEdge (target.incidence.portEdge
        (originalPort hWF hC firstLayer labels presentations tau
          hepsilon state hregular hD hinjective query port).1)) =
        (physicalCollisionWordLineEquivIdentity Word).symm
          ((WordRaw).lineOfEdge ((WordRaw).portEdge port)) :=
  Classical.choose_spec (original_port_exists hWF hC firstLayer labels presentations tau
    hepsilon state hregular hD hinjective query port)

/-- Every actual strict-word raw port corresponds to its unique ORIGINAL
raw port, retaining the decoded atom, Side and physical particle. -/
def definition73OriginalTargetPrefixPortEquiv :
    (WordRaw).Port ≃
      {port : target.incidence.Port // state.2 (target.incidence.portAtom port) < (query : ℝ)} :=
  Equiv.ofBijective
    (originalPort hWF hC firstLayer labels presentations tau hepsilon state hregular hD
      hinjective query) (by
    constructor
    · intro first second equal
      have firstSpec := originalPort_spec hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query first
      have secondSpec := originalPort_spec hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query second
      have ports := congrArg Subtype.val equal
      apply word_port_unique
      · apply (AtomEquiv).injective
        apply Subtype.ext
        exact firstSpec.1.symm.trans
          ((congrArg target.incidence.portAtom ports).trans secondSpec.1)
      · exact firstSpec.2.1.symm.trans
          ((congrArg target.incidence.portSide ports).trans secondSpec.2.1)
      · exact firstSpec.2.2.symm.trans
          ((congrArg (fun port => labels
            (target.incidence.lineOfEdge (target.incidence.portEdge port))) ports).trans
              secondSpec.2.2)
    · intro sourcePort
      let atom : {atom : target.incidence.Atom // state.2 atom < (query : ℝ)} :=
        ⟨target.incidence.portAtom sourcePort.1, sourcePort.2⟩
      let event : Fin (Word).length :=
        (physicalCollisionWordAtomEquivIdentity Word).symm ((AtomEquiv).symm atom)
      have atomEq : ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1 =
          target.incidence.portAtom sourcePort.1 := by
        simp only [event, Equiv.apply_symm_apply, atom]
      have member := presentation_owner_mem labels
        (presentations ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1)
          sourcePort.1 atomEq.symm
      rw [← original_atom_pair hWF hC firstLayer labels presentations tau hepsilon state
        hregular hD hinjective query event, Sym2.mem_iff] at member
      have slotExists : ∃ slot : Bool,
          labels (target.incidence.lineOfEdge (target.incidence.portEdge sourcePort.1)) =
            physicalCollisionWordParticipant Word event slot := by
        rcases member with first | second
        · exact ⟨false, first⟩
        · exact ⟨true, second⟩
      obtain ⟨slot, owner⟩ := slotExists
      let wordPort := physicalCollisionWordPortEquivIdentity Word
        (event, slot, target.incidence.portSide sourcePort.1)
      refine ⟨wordPort, ?_⟩
      apply Subtype.ext
      have spec := originalPort_spec hWF hC firstLayer labels presentations tau hepsilon
        state hregular hD hinjective query wordPort
      simp only [wordPort, physicalCollisionWordRawIncidence_portAtom_naming,
        physicalCollisionWordRawIncidence_portSide_naming,
        physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply] at spec
      exact presentation_port_unique hWF.linePathWellFormed labels
        (presentations (target.incidence.portAtom sourcePort.1)) _ sourcePort.1
          (spec.1.trans atomEq) rfl spec.2.1 (spec.2.2.trans owner.symm))

/-- The port decoder uses exactly the existing strict original-atom decoder. -/
theorem definition73OriginalTargetPrefixPortEquiv_atom (port : (WordRaw).Port) :
    target.incidence.portAtom ((definition73OriginalTargetPrefixPortEquiv hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query) port).1 =
        ((AtomEquiv) ((WordRaw).portAtom port)).1 :=
  (originalPort_spec hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query port).1

/-- Both incoming and outgoing original sides are retained literally. -/
theorem definition73OriginalTargetPrefixPortEquiv_side (port : (WordRaw).Port) :
    target.incidence.portSide ((definition73OriginalTargetPrefixPortEquiv hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query) port).1 =
        (WordRaw).portSide port :=
  (originalPort_spec hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query port).2.1

/-- Literal physical owner equality, with no ordered-slot alignment premise. -/
theorem definition73OriginalTargetPrefixPortEquiv_physicalOwner (port : (WordRaw).Port) :
    labels (target.incidence.lineOfEdge (target.incidence.portEdge
      ((definition73OriginalTargetPrefixPortEquiv hWF hC firstLayer labels presentations
        tau hepsilon state hregular hD hinjective query) port).1)) =
      (physicalCollisionWordLineEquivIdentity Word).symm
        ((WordRaw).lineOfEdge ((WordRaw).portEdge port)) :=
  (originalPort_spec hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query port).2.2

/-- ALL actual word lines correspond to the original normalized physical
lines; untouched particles are not removed by the atom cutoff. -/
def definition73OriginalTargetPrefixLineEquiv :
    (WordRaw).Line ≃ target.incidence.Line :=
  (physicalCollisionWordLineEquivIdentity Word).symm.trans labels.symm

/-- The exact port map commutes with the all-physical-line equivalence.
This is an owner square, not an equality or map of original edge identities. -/
theorem definition73OriginalTargetPrefixPortEquiv_line (port : (WordRaw).Port) :
    target.incidence.lineOfEdge (target.incidence.portEdge
      ((definition73OriginalTargetPrefixPortEquiv hWF hC firstLayer labels presentations
        tau hepsilon state hregular hD hinjective query) port).1) =
      (definition73OriginalTargetPrefixLineEquiv hWF labels presentations tau hepsilon state
        hregular hD hinjective query)
          ((WordRaw).lineOfEdge ((WordRaw).portEdge port)) := by
  apply labels.injective
  change labels _ = labels (labels.symm
    ((physicalCollisionWordLineEquivIdentity Word).symm
      ((WordRaw).lineOfEdge ((WordRaw).portEdge port))))
  rw [labels.apply_symm_apply]
  exact
    definition73OriginalTargetPrefixPortEquiv_physicalOwner hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port

end

end Boltzmann.Molecule.MoleculeData.WellFormed
