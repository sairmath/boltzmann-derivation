module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeEarlierReader
public import Boltzmann.Estimates.Prop1217ActualPhysicalWitnessEvent
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderRestoration

/-!
# The original geometric C-three witness at its actual canonical head

Corrected goodness is decomposed using the original Definition 9.4.
Initial gains and owned initial links remain their literal alternatives.
Only its geometric alternatives enter the four-event consumer. Every
external parameter is an atom/port of the same computed free child,
chosen before a state. All phase and signed-clock values are read from
one original source state in its original support and cell.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalThreeGeometricEvent

open Classical Boltzmann.Molecule
open HardSphere HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback
open Section92ActualWordCanonicalThreeEarlierReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree.P818
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualNormalCNativeState

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

private theorem actual_cell_target_facts (output : Output constants input)
    (leaf : Leaf output.word)
    (z : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (inside : z ∈ input.support ∩ originalCell input output.word leaf) :
    let state := (output.word.trace leaf.1).stateTransport
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full z)
    state ∈ (goodnessContext input output.word leaf).restriction ∧
      ∀ atom, state ∈
        (ActualNativeFreeSpine.canonicalFamily
          (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon := by
  intro state
  refine ⟨?_, ?_⟩
  · refine ⟨stageMap (output.word.trace leaf.1) input.full z, ⟨z, inside, rfl⟩, ?_⟩
    exact (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((output.word.trace leaf.1).target_isFull input.full)).apply_symm_apply state
  · exact regular_stateTransport (output.word.trace leaf.1) input.presentations
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed)
      epsilon _ inside.1.2

/-- The actual original unselected C-three supplies its original gain or
owned link, or the literal four-port geometric event at its SAME computed
native child. The external parameter's free-child port is chosen before
all original states; no geometric event or matching reader is assumed. -/
theorem actual_c_three_geometric_fixed_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              ∀ (z : Definition73RealAssociatedVariables d source.molecule.data.incidence),
                z ∈ input.support ∩ originalCell input output.word leaf →
                let state := (output.word.trace leaf.1).stateTransport
                  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full z)
                let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                  (Finset.univ.erase s) d (actualComponentState output leaf no33B i d state)
                let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                  (actualComponentState output leaf no33B i d state)
                ∀ atom : fixed.incidence.Atom,
                  q1217ThreePortEvent atom port (farThreshold d epsilon) (nearThreshold d epsilon)
                    ((external.map fun pair => value.2 pair.1).getD 0)
                    ((external.map fun pair => (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0)
                    child := by
  obtain ⟨good, native⟩ := actual_unselected_c_three_frame_fixed_slot
    output leaf no33B i X site lookup atoms three kind unselected
  rcases good with original | marked
  · rcases original with ⟨_shape, n, singleton, e1, fixedEnd, fixedOwnerN, alternative⟩
    have same : n = site := (Finset.singleton_injective (singleton.symm.trans atoms))
    have fixedOwner : (output.word.target leaf.1).incidence.portAtom e1 = site := fixedOwnerN.trans same
    rw [same] at alternative
    let R := actualComponentFreeRemainder output leaf no33B i
    obtain ⟨s, read, kindR, shape, port, originalFixed, _uniqueFixed, nativeSlot, childRead⟩ := native
    obtain ⟨s', read', _kind', _shape', _fixedPorts, complete⟩ :=
      actual_original_c_three_frame_ports output leaf no33B i X site lookup atoms three kind
    have sameSite : s' = s := R.atom.injective (read'.trans read.symm)
    subst s'
    let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
    let F := R.peel (Finset.univ.erase s)
    have fixedPort : fixed.incidence.edgeForm (fixed.incidence.portEdge port) =
        .nonemptyEnd .fixed := (_fixedPorts port).mp originalFixed
    let lift (p : (output.word.target leaf.1).incidence.Port)
        (owner : (output.word.target leaf.1).incidence.portAtom p = site) : fixed.incidence.Port :=
      Classical.choose (complete p owner)
    have decoded (p : (output.word.target leaf.1).incidence.Port)
        (owner : (output.word.target leaf.1).incidence.portAtom p = site) :
        R.port (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false
          (lift p owner)).val = p := Classical.choose_spec (complete p owner)
    have liftFixed : lift e1 fixedOwner = port := by
      -- Ports at this fixed child carry the actual same source labels.
      have completeRead := decoded e1 fixedOwner
      have fixedLift : fixed.incidence.edgeForm (fixed.incidence.portEdge (lift e1 fixedOwner)) =
          .nonemptyEnd .fixed := by
        apply (_fixedPorts (lift e1 fixedOwner)).mp
        rw [completeRead]
        exact fixedEnd
      obtain ⟨_, _chosen, _, _, _, _, _, _, _form, unique, _, _, _, _⟩ :=
        ActualNormalCCarriers.exists_fixed_family_and_carriers R.data R.wf R.full s kindR shape
      exact ((unique _).mp fixedLift).trans ((unique _).mp fixedPort).symm
    have phaseRead (p : (output.word.target leaf.1).incidence.Port)
        (owner : (output.word.target leaf.1).incidence.portAtom p = site)
        (state : Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence)
        (regular : ∀ atom, state ∈
          (ActualNativeFreeSpine.canonicalFamily
            (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) :
        (ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
          (actualComponentState output leaf no33B i d state)).1
            (fixed.incidence.portEdge (lift p owner)) =
          state.1 ((output.word.target leaf.1).incidence.portEdge p) := by
      rw [(childRead d state regular).1 (lift p owner), decoded p owner]
    have different (p q : (output.word.target leaf.1).incidence.Port)
        (hp : (output.word.target leaf.1).incidence.portAtom p = site)
        (hq : (output.word.target leaf.1).incidence.portAtom q = site)
        (apart : p ≠ q) : lift p hp ≠ lift q hq := by
      intro equal
      exact apart ((decoded p hp).symm.trans ((congrArg
        (fun r => R.port (generalCutOutputPortEquiv R.data R.wf
          (Finset.univ.erase s) false r).val) equal).trans (decoded q hq)))
    have owner (p : fixed.incidence.Port) (atom : fixed.incidence.Atom) :
        fixed.incidence.portAtom p = atom := fixed_onlyAtom R.data R.wf s shape atom _
    have nonO (atom : fixed.incidence.Atom) : fixed.incidence.atomKind atom ≠ .O := by
      rw [fixed_kind R.data R.wf s kindR atom]
      decide
    rcases alternative with external | pair
    · obtain ⟨old, q, earlier, time | position⟩ := external
      · obtain ⟨sE, readE, _kindE, _shapeE, _free, _next, _head, readers⟩ :=
          actual_c_three_earlier_live_reader output leaf no33B i X site lookup atoms three kind unselected
        have sameE : sE = s := R.atom.injective (readE.trans read.symm)
        subst sE
        obtain ⟨a, readOld, p, readPort, own, reader⟩ := readers old q earlier
        right; right
        refine ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, some (a, p), ?_, ?_⟩
        · intro a' p' same
          have pairEq := Option.some.inj same
          cases pairEq
          exact ⟨own, by rw [readOld, readPort]; exact earlier⟩
        · intro z inside state value child atom
          obtain ⟨inRestriction, regular⟩ := actual_cell_target_facts output leaf z inside
          have readValue := reader d state regular
          left
          change |child.2 atom - value.2 a| ≤ farThreshold d epsilon
          rw [(childRead d state regular).2 atom, readValue.2]
          exact time state inRestriction
      · obtain ⟨p, freePort, atSite, _serial, close | linked⟩ := position
        · obtain ⟨sE, readE, _kindE, _shapeE, _free, _next, _head, readers⟩ :=
            actual_c_three_earlier_live_reader output leaf no33B i X site lookup atoms three kind unselected
          have sameE : sE = s := R.atom.injective (readE.trans read.symm)
          subst sE
          obtain ⟨a, readOld, pOld, readPort, own, reader⟩ := readers old q earlier
          right; right
          refine ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, some (a, pOld), ?_, ?_⟩
          · intro a' p' same
            have pairEq := Option.some.inj same
            cases pairEq
            exact ⟨own, by rw [readOld, readPort]; exact earlier⟩
          · intro z inside state value child atom
            obtain ⟨inRestriction, regular⟩ := actual_cell_target_facts output leaf z inside
            have readValue := reader d state regular
            have apart : p ≠ e1 := by
              intro equal
              have incompatible := freePort.2
              rw [equal, fixedEnd.2] at incompatible
              cases incompatible
            right; right; left
            refine ⟨lift p atSite, owner _ atom, ?_, fun isO => False.elim (nonO atom isO), ?_⟩
            · rw [← liftFixed]
              exact different p e1 atSite fixedOwner apart
            · change ‖(child.1 (fixed.incidence.portEdge (lift p atSite))).1 -
                (value.1 (F.data.incidence.portEdge pOld)).1‖ ≤ nearThreshold d epsilon
              rw [phaseRead p atSite state regular, readValue.1]
              simpa only [dist_eq_norm, goodnessContext] using close state inRestriction
        · right; left; left
          exact ⟨old, q, p, e1, earlier, fixedEnd, freePort, atSite, linked⟩
    · obtain ⟨p, q, pairAt, velocity | position | linked⟩ := pair
      · right; right
        refine ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, none, ?_, ?_⟩
        · intro a p impossible
          cases impossible
        · intro z inside state value child atom
          obtain ⟨inRestriction, regular⟩ := actual_cell_target_facts output leaf z inside
          right; left
          refine ⟨lift p pairAt.1, lift q pairAt.2.1, owner _ atom, owner _ atom,
            different p q pairAt.1 pairAt.2.1 pairAt.2.2.1,
            fun isO => False.elim (nonO atom isO), ?_⟩
          rw [phaseRead p pairAt.1 state regular, phaseRead q pairAt.2.1 state regular]
          simpa only [dist_eq_norm, goodnessContext] using velocity state inRestriction
      · right; right
        refine ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, none, ?_, ?_⟩
        · intro a p impossible
          cases impossible
        · intro z inside state value child atom
          obtain ⟨inRestriction, regular⟩ := actual_cell_target_facts output leaf z inside
          right; right; right
          refine ⟨lift p pairAt.1, lift q pairAt.2.1, owner _ atom, owner _ atom,
            different p q pairAt.1 pairAt.2.1 pairAt.2.2.1,
            fun isO => False.elim (nonO atom isO), ?_⟩
          rw [phaseRead p pairAt.1 state regular, phaseRead q pairAt.2.1 state regular]
          simpa only [dist_eq_norm, goodnessContext] using position state inRestriction
      · right; left; right
        exact ⟨p, q, pairAt, linked⟩
  · left
    exact marked.2

/-- The original public event statement is preserved by forgetting only
its additional fixed-end provenance. Its witnesses and events are the same
ones produced by the strengthened actual-source construction. -/
theorem actual_c_three_geometric_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              ∀ (z : Definition73RealAssociatedVariables d source.molecule.data.incidence),
                z ∈ input.support ∩ originalCell input output.word leaf →
                let state := (output.word.trace leaf.1).stateTransport
                  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full z)
                let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                  (Finset.univ.erase s) d (actualComponentState output leaf no33B i d state)
                let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                  (actualComponentState output leaf no33B i d state)
                ∀ atom : fixed.incidence.Atom,
                  q1217ThreePortEvent atom port (farThreshold d epsilon) (nearThreshold d epsilon)
                    ((external.map fun pair => value.2 pair.1).getD 0)
                    ((external.map fun pair => (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0)
                    child := by
  rcases actual_c_three_geometric_fixed_event_or_original_payment output leaf no33B i X site
    lookup atoms three kind unselected with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, _fixedPort, nativeSlot,
      external, ownsExternal, event⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, nativeSlot,
      external, ownsExternal, event⟩)

end

end Boltzmann.Estimates.Section92ActualWordCanonicalThreeGeometricEvent
