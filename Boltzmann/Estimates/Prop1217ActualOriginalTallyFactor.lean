module

public import Boltzmann.Estimates.Prop1217ActualOutputInheritedFactor
public import Boltzmann.Estimates.Prop1217ActualPrefixOutputFactor
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData

/-!
# One original D, its actual O-prefix, actual cut and actual tally history

Compose the existing physical maps without changing a coordinate. The
literal original raw-link decoder passes through the actual prefix and
cut, while both history fields come from the SAME native tally. Every
inherited link used at its cut ports evaluates the exact pre-deletion
factor. Native contact and phase alignment are derived from original
regular contact, not supplied as an output oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Compose only the actual physical readers and this same tally's
generated history, with Definition 9.4 inherited links. -/
noncomputable def q1217_actual_original_tally_data
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (D : source.incidence.SplittingData d)
    (T : (generalCutOutputData target trace.target_wellFormed selection side).incidence.proposition1217Tally) :
    (generalCutOutputData target trace.target_wellFormed selection side).incidence.SplittingData d :=
  q1217_actual_tally_splittingData
    (q1217_inherited_link_splittingData
      (p1218_actual_output_splittingData target trace.target_wellFormed selection side
        (q1218_actual_prefix_splittingData trace D))
      (generalCutOutputData target trace.target_wellFormed selection side).links) T

/-- Physical phases, clocks and layers remain original actual readers;
the chronological and cut-port histories are constructed from the SAME T. -/
theorem q1217_actual_original_tally_readers
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (D : source.incidence.SplittingData d)
    (T : (generalCutOutputData target trace.target_wellFormed selection side).incidence.proposition1217Tally) :
    let native := generalCutOutputData target trace.target_wellFormed selection side
    let atoms := generalCutOutputAtomEquiv target trace.target_wellFormed selection side
    let actual := q1217_actual_original_tally_data trace selection side D T
    actual.eps = D.eps ∧
      (∀ edge, (actual.x edge, actual.v edge) =
        p1218_actual_output_phase_reader target trace.target_wellFormed selection side d
          (trace.stateTransport ((fun edge => (D.x edge, D.v edge)), D.t)).1 edge) ∧
      (∀ atom, actual.t atom = D.t (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ atom, actual.layer atom = D.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ A B, actual.precedesCut A B ↔ native.incidence.CutPrecedes
        (q1217StepsCutTree native.incidence T.steps) A B) ∧
      ∀ sa ∈ T.steps, ∀ port, actual.freeEndOrBondIn sa.2 port ↔
        native.incidence.portAtom port ∈ sa.2 ∧
          (native.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            native.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free) := by
  intro native atoms actual
  obtain ⟨_, clocks, _, _, _⟩ := q1218_actual_prefix_splittingData_readers trace D
  refine ⟨rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ _ => Iff.rfl, ?_⟩
  · intro atom
    exact clocks (atoms atom).val
  · exact q1217_actual_tally_port_history _ T

/-- Every inherited link used by the SAME actual tally is the exact
single-link factor of one pre-deletion original raw identity, including
its full printed relation and any explicit original boundary convention. -/
theorem q1217_actual_original_tally_link_factor
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (D : source.incidence.SplittingData d)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun edge => (D.x edge, D.v edge)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (outputLabels : NormalizedLineLabeling
      (generalCutOutputData target trace.target_wellFormed selection side).incidence)
    (T : (generalCutOutputData target trace.target_wellFormed selection side).incidence.proposition1217Tally)
    (e f : (generalCutOutputData target trace.target_wellFormed selection side).incidence.Edge) :
    let actual := q1217_actual_original_tally_data trace selection side D T
    actual.initialLink e f →
      ∃ link : (generalCutOutputData target trace.target_wellFormed selection side).incidence.Link,
        let original := (q1218_actual_prefix_linkEquiv trace).symm
          (q1217_actual_output_original_link target trace.target_wellFormed selection side link)
        dist (actual.x e) (actual.x f) =
          initialLinkDistance trace.source_wellFormed sourceLabels
            (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels
              (fun edge => (D.x edge, D.v edge))) original ∧
        (∀ value, InitialLinkDistanceFactorRelation d actual.eps (dist (actual.x e) (actual.x f)) value ↔
          InitialLinkDistanceFactorRelation d D.eps
            (initialLinkDistance trace.source_wellFormed sourceLabels
              (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels
                (fun edge => (D.x edge, D.v edge))) original) value) ∧
        ∀ convention, initialLinkDistanceFactor convention d actual.eps (dist (actual.x e) (actual.x f)) =
          initialLinkSingleFactor trace.source_wellFormed sourceLabels convention D.eps
            (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels
              (fun edge => (D.x edge, D.v edge))) original := by
  intro actual linked
  let current := q1218_actual_prefix_splittingData trace D
  let currentLabels := trace.transportNormalizedLineLabeling sourceLabels
  let family := trace.target_wellFormed.definition73AtomBranchPresentationFamily
  have contact : ∀ atom, ((fun edge => (current.x edge, current.v edge)), current.t) ∈
      (family atom).definition73RegularContactStateSet current.eps :=
    q1218_actual_prefix_regularContact trace presentations D.eps
      ((fun edge => (D.x edge, D.v edge)), D.t) regular family
  obtain ⟨link, distance, _, _⟩ := q1217_actual_output_inherited_original_factor target trace.target_wellFormed
    selection side current family contact currentLabels outputLabels T e f linked
  have originalDistance := q1217_actual_prefix_original_link_distance trace sourceLabels currentLabels
    presentations D.eps ((fun edge => (D.x edge, D.v edge)), D.t) regular
    (q1217_actual_output_original_link target trace.target_wellFormed selection side link)
  have exactDistance : dist (actual.x e) (actual.x f) =
      initialLinkDistance trace.source_wellFormed sourceLabels
        (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels
          (fun edge => (D.x edge, D.v edge)))
        ((q1218_actual_prefix_linkEquiv trace).symm
          (q1217_actual_output_original_link target trace.target_wellFormed selection side link)) :=
    distance.trans originalDistance
  refine ⟨link, exactDistance, ?_, ?_⟩
  · intro value
    rw [exactDistance]
    rfl
  · intro convention
    rw [exactDistance]
    rfl

end Boltzmann.HardSphere
