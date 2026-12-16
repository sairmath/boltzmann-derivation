module

public import Boltzmann.Molecule.Definition818ActualCreatedFixedOrigin

/-!
# Actual creation events retain specified earlier terminal edge origins

Formalization of the creation-history part of Remark 8.17,
locked arXiv:2408.07818v3, printed page 74.

An event names an actual cut node in the EXISTING CutTree together with
its literal affected class and fixed copy. Its fixed and star locations
are constructed recursively from the current-cut routing theorem, not
chosen from a phase equality. Every descendant injection retains the
same actual terminal edge. The star terminal strictly precedes the fixed
terminal and has bond or free nonempty-end form.

The coordinate identity is uniform in dimension, root fixed parameters
and complete terminal inputs. A fixed-child event uses the boundary from
the SAME reconstructed free tuple. There is no fullness, all-C, semantic
noninheritance, source-law or default-coordinate premise. Isolated empty
components are retained. This does not identify the singleton-lowest-C
anchor with the printed external bottom edge or assert a native singular
cut law or unrestricted Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCreatedEventOrigin

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCreatedFixedOrigin ActualTerminalRetainedFixed ActualTerminalStarOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

/-- A literal current class/copy or an actual creation event in one
child. Leaves have no creation events, regardless of their components. -/
def CreatedEvent {data : MoleculeData} {wellFormed : data.WellFormed} :
    CutTree data wellFormed → Type
  | .leaf _ _ => Empty
  | .cut selection free fixed =>
      (Σ edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection,
        AffectedFixedCopy wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection edgeClass) ⊕
        (CreatedEvent free ⊕ CreatedEvent fixed)

/-- The terminal fixed edge belonging to THIS specified creation event,
retained through every later cut and component restriction. -/
def createdFixedLocation {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    CreatedEvent tree → Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence :=
  match tree with
  | .leaf _ _ => fun event => nomatch event
  | .cut selection free fixed => fun event =>
      match event with
      | Sum.inl block =>
          let located := terminalRetainedFixed fixed
            (createdFixedOutput data wellFormed selection block.1 block.2)
          ⟨Sum.inr located.1, located.2⟩
      | Sum.inr (Sum.inl child) =>
          let located := createdFixedLocation free child
          ⟨Sum.inl located.1, located.2⟩
      | Sum.inr (Sum.inr child) =>
          let located := createdFixedLocation fixed child
          ⟨Sum.inr located.1, located.2⟩

/-- Locate the actual endpoint-complete free anchor of THIS event in
the existing terminal star partition; child embeddings keep its identity. -/
def createdStarLocation {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    CreatedEvent tree → Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence :=
  match tree with
  | .leaf _ _ => fun event => nomatch event
  | .cut selection free fixed => fun event =>
      match event with
      | Sum.inl block =>
          let located := (terminalStarSigmaEquiv free).symm
            (generalCutAnchorFreeStar data wellFormed selection block.1)
          ⟨Sum.inl located.1, located.2⟩
      | Sum.inr (Sum.inl child) =>
          let located := createdStarLocation free child
          ⟨Sum.inl located.1, located.2⟩
      | Sum.inr (Sum.inr child) =>
          let located := createdStarLocation fixed child
          ⟨Sum.inr located.1, located.2⟩

/-- Every specified creation node has an actual earlier bond/free-end
origin, with its literal two locations fixed before all coordinate inputs. -/
theorem createdEvent_earlier {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ event : CreatedEvent tree,
      let fixedLocation := createdFixedLocation tree event
      let starLocation := createdStarLocation tree event
      terminalEquivFin tree starLocation.1 < terminalEquivFin tree fixedLocation.1 ∧
        ((terminalData tree starLocation.1).incidence.edgeForm starLocation.2.val = .bond ∨
          (terminalData tree starLocation.1).incidence.edgeForm starLocation.2.val =
            .nonemptyEnd .free) ∧
        ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
          (inputs : (terminal : TerminalComponent tree) →
            Definition73RealAssociatedVariables d (terminalData tree terminal).incidence),
          terminalFixedParameters tree d originalFixed inputs fixedLocation.1 fixedLocation.2 =
            (inputs starLocation.1).1 starLocation.2 := by
  induction tree with
  | leaf data wellFormed =>
      intro event
      exact Empty.elim event
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro event
      rcases event with block | child | child
      · exact specified_created_copy_earlier data wellFormed selection free fixed block.1 block.2
      · obtain ⟨before, form, readback⟩ := ihFree child
        refine ⟨?_, form, ?_⟩
        · change (terminalEquivFin free (createdStarLocation free child).1).val <
            (terminalEquivFin free (createdFixedLocation free child).1).val
          exact before
        · intro d originalFixed inputs
          change terminalFixedParameters free d
              (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
              (fun terminal => inputs (Sum.inl terminal))
              (createdFixedLocation free child).1 (createdFixedLocation free child).2 =
            (inputs (Sum.inl (createdStarLocation free child).1)).1
              (createdStarLocation free child).2
          exact readback d
            (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
            (fun terminal => inputs (Sum.inl terminal))
      · obtain ⟨before, form, readback⟩ := ihFixed child
        refine ⟨?_, form, ?_⟩
        · change terminalCount free +
              (terminalEquivFin fixed (createdStarLocation fixed child).1).val <
            terminalCount free +
              (terminalEquivFin fixed (createdFixedLocation fixed child).1).val
          exact Nat.add_lt_add_left before _
        · intro d originalFixed inputs
          let outer := (terminalMeasurableEquiv free d).symm
            (fun terminal => inputs (Sum.inl terminal))
          let boundary := generalCutOutputFixedParameters data wellFormed selection d false
            (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
          change terminalFixedParameters fixed d boundary
              (fun terminal => inputs (Sum.inr terminal))
              (createdFixedLocation fixed child).1 (createdFixedLocation fixed child).2 =
            (inputs (Sum.inr (createdStarLocation fixed child).1)).1
              (createdStarLocation fixed child).2
          exact readback d boundary (fun terminal => inputs (Sum.inr terminal))

end

end Boltzmann.Molecule.ActualCreatedEventOrigin
