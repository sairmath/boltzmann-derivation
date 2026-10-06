module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalFactor
public import Boltzmann.Estimates.Prop1218ActualPrefixLinkReader
public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput

/-!
# Original link factors through the same actual O-prefix and cut output

Compose the genuine O-deletion Link equivalence with the actual cut's
internal-link decoder. Original regular contact supplies exact bottom-end
phase transport through that prefix. Every retained cut-output factor is
therefore the factor of its SAME pre-deletion raw Link identity, with the
same explicit original boundary choice. There is no new physical source
or assumption that every crossing link belongs to a standalone output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- A partial actual O-prefix preserves each original raw-link distance
under independent original and target normalized particle labelings. -/
theorem q1217_actual_prefix_original_link_distance
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (link : target.incidence.Link) :
    initialLinkDistance trace.target_wellFormed targetLabels
        (definition73NormalizedBottomEndConfiguration trace.target_wellFormed.lineEndWellFormed targetLabels
          (trace.stateTransport state).1) link =
      initialLinkDistance trace.source_wellFormed sourceLabels
        (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels state.1)
        ((q1218_actual_prefix_linkEquiv trace).symm link) := by
  let original := (q1218_actual_prefix_linkEquiv trace).symm link
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (source.links.linkEnds original)
  change Sym2.mk first second = source.links.linkEnds original at ends
  have targetEnds := q1218_actual_prefix_linkEnds trace original
  change target.links.linkEnds ((q1218_actual_prefix_linkEquiv trace)
    ((q1218_actual_prefix_linkEquiv trace).symm link)) = _ at targetEnds
  rw [Equiv.apply_symm_apply, ← ends, Sym2.map_mk] at targetEnds
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk trace.target_wellFormed targetLabels _ link
      (q1218_actual_prefix_bottomEndEquiv trace first) (q1218_actual_prefix_bottomEndEquiv trace second) targetEnds,
    initialLinkDistance_eq_of_linkEnds_eq_mk trace.source_wellFormed sourceLabels _ original first second ends.symm]
  simp only [definition73NormalizedBottomEndConfiguration_apply,
    trace.target_wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge,
    trace.source_wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
  rw [q1218_actual_prefix_bottomEndPhase trace presentations epsilon state regular first,
    q1218_actual_prefix_bottomEndPhase trace presentations epsilon state regular second]

/-- The actual output's retained link reads exactly its pre-deletion
original link, after both genuine operations and their existing phase maps. -/
theorem q1217_actual_prefix_output_original_distance
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (outputLabels : NormalizedLineLabeling
      (generalCutOutputData target trace.target_wellFormed selection side).incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (link : (generalCutOutputData target trace.target_wellFormed selection side).incidence.Link) :
    initialLinkDistance (generalCutOutputData_wellFormed target trace.target_wellFormed selection side) outputLabels
        (definition73NormalizedBottomEndConfiguration
          (generalCutOutputData_wellFormed target trace.target_wellFormed selection side).lineEndWellFormed outputLabels
          (p1218_actual_output_phase_reader target trace.target_wellFormed selection side d
            (trace.stateTransport state).1)) link =
      initialLinkDistance trace.source_wellFormed sourceLabels
        (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels state.1)
        ((q1218_actual_prefix_linkEquiv trace).symm
          (q1217_actual_output_original_link target trace.target_wellFormed selection side link)) := by
  rw [q1217_actual_output_original_link_distance target trace.target_wellFormed selection side
    (trace.transportNormalizedLineLabeling sourceLabels) outputLabels (trace.stateTransport state).1 link]
  exact q1217_actual_prefix_original_link_distance trace sourceLabels
    (trace.transportNormalizedLineLabeling sourceLabels) presentations epsilon state regular _

/-- The whole printed relation is the same pre-deletion factor relation,
including both allowed values at separation epsilon. -/
theorem q1217_actual_prefix_output_original_factor_relation
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (outputLabels : NormalizedLineLabeling
      (generalCutOutputData target trace.target_wellFormed selection side).incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (link : (generalCutOutputData target trace.target_wellFormed selection side).incidence.Link) (value : ℝ) :
    InitialLinkDistanceFactorRelation d epsilon
        (initialLinkDistance (generalCutOutputData_wellFormed target trace.target_wellFormed selection side) outputLabels
          (definition73NormalizedBottomEndConfiguration
            (generalCutOutputData_wellFormed target trace.target_wellFormed selection side).lineEndWellFormed outputLabels
            (p1218_actual_output_phase_reader target trace.target_wellFormed selection side d
              (trace.stateTransport state).1)) link) value ↔
      InitialLinkDistanceFactorRelation d epsilon
        (initialLinkDistance trace.source_wellFormed sourceLabels
          (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels state.1)
          ((q1218_actual_prefix_linkEquiv trace).symm
            (q1217_actual_output_original_link target trace.target_wellFormed selection side link))) value := by
  rw [q1217_actual_prefix_output_original_distance trace selection side sourceLabels outputLabels
    presentations epsilon state regular link]

/-- Keep exactly the original raw link's boundary convention through
the actual O-prefix and the actual free or fixed component output. -/
theorem q1217_actual_prefix_output_original_single_factor
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) (side : Bool) {d : ℕ}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (outputLabels : NormalizedLineLabeling
      (generalCutOutputData target trace.target_wellFormed selection side).incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (link : (generalCutOutputData target trace.target_wellFormed selection side).incidence.Link)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention) :
    let original := (q1218_actual_prefix_linkEquiv trace).symm
      (q1217_actual_output_original_link target trace.target_wellFormed selection side link)
    initialLinkSingleFactor (generalCutOutputData_wellFormed target trace.target_wellFormed selection side) outputLabels
        (boundary original) epsilon
        (definition73NormalizedBottomEndConfiguration
          (generalCutOutputData_wellFormed target trace.target_wellFormed selection side).lineEndWellFormed outputLabels
          (p1218_actual_output_phase_reader target trace.target_wellFormed selection side d
            (trace.stateTransport state).1)) link =
      initialLinkSingleFactor trace.source_wellFormed sourceLabels (boundary original) epsilon
        (definition73NormalizedBottomEndConfiguration trace.source_wellFormed.lineEndWellFormed sourceLabels state.1)
        original := by
  intro original
  unfold initialLinkSingleFactor
  rw [q1217_actual_prefix_output_original_distance trace selection side sourceLabels outputLabels
    presentations epsilon state regular link]

end Boltzmann.HardSphere
