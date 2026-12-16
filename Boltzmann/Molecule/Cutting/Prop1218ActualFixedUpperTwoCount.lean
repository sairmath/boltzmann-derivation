module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedNoUpperTwo
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Exact original upper-M2 cardinality on the actual retained molecule

Lift each original intact two-line witness through the literal atom and
port equivalences. Distinct bottom ports remain on different native lines;
intact original visibility becomes native visibility. Together with the
existing reflection theorem this identifies the actual original source
family in both directions, with no loss in its cardinality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- An original current-state upper two-connection lifts to the actual
retained molecule with its literal native atom and port representatives. -/
theorem p1218_actual_fixed_twoConnection_native
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    ∀ n, data.incidence.proposition1218UpperTwoConnection U (atoms n).val →
      F.incidence.proposition1218UpperTwoConnection W n := by
  intro F atoms W n connection
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf U.stateᶜ false
  let native := generalCutOutputData_wellFormed data wf U.stateᶜ false
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf U.stateᶜ false
  obtain ⟨upper, p, pBottom, q, qBottom, lines, pLive, qLive⟩ := connection
  have liftPort (r : M.Port) (bottom : r ∈ M.bottomPortsAt (atoms n).val)
      (live : M.SegmentIntact U.state (M.portEdge r) ∧
        ∃ b ∈ U.lower, M.SeesAtom r b) :
      ∃ s ∈ F.incidence.bottomPortsAt n, (ports s).val = r ∧
        F.incidence.SegmentIntact W.state (F.incidence.portEdge s) ∧
        ∃ b ∈ W.lower, F.incidence.SeesAtom s b := by
    obtain ⟨based, side⟩ := (M.mem_bottomPortsAt _ _).mp bottom
    have selected : decide (M.portAtom r ∈ U.stateᶜ) = false := by
      rw [based]
      exact (atoms n).property
    let s := ports.symm ⟨r, selected⟩
    have decoded : (ports s).val = r := congrArg Subtype.val (ports.apply_symm_apply _)
    have sOwner : F.incidence.portAtom s = n := by
      apply atoms.injective
      exact Subtype.ext ((owner s).symm.trans ((congrArg M.portAtom decoded).trans based))
    obtain ⟨b, lower, sees⟩ := live.2
    have retained : decide (b ∈ U.stateᶜ) = false := by
      simp only [Finset.mem_compl, proposition1217_lower_subset_state U lower, not_true_eq_false, decide_false]
    let a := atoms.symm ⟨b, retained⟩
    have aDecode : (atoms a).val = b := congrArg Subtype.val (atoms.apply_symm_apply _)
    refine ⟨s, (F.incidence.mem_bottomPortsAt _ _).mpr
      ⟨sOwner, (sides s).trans ((congrArg M.portSide decoded).trans side)⟩, decoded,
      (fun x _ => Finset.mem_univ x), a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, aDecode.symm ▸ lower⟩, ?_⟩
    apply (p1218_stageFour_fixed_state_intact_sees_iff data wf U.state s a (by
      change M.SegmentIntact U.state (M.portEdge (ports s).val)
      rw [decoded]
      exact live.1)).mpr
    change M.SeesAtom (ports s).val (atoms a).val
    rw [decoded, aDecode]
    exact sees
  obtain ⟨pNative, pMember, pDecode, pWitness⟩ := liftPort p pBottom pLive
  obtain ⟨qNative, qMember, qDecode, qWitness⟩ := liftPort q qBottom qLive
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, upper⟩,
    pNative, pMember, qNative, qMember, ?_, pWitness, qWitness⟩
  intro equal
  have bp := (F.incidence.mem_bottomPortsAt _ _).mp pMember
  have bq := (F.incidence.mem_bottomPortsAt _ _).mp qMember
  have same := F.incidence.port_eq_of_same_atom_side_line native.linePathWellFormed
    native.parentAcyclic (bp.1.trans bq.1.symm) (bp.2.trans bq.2.symm) equal
  have oldSame : p = q := pDecode.symm.trans ((congrArg (fun r => (ports r).val) same).trans qDecode)
  exact lines (congrArg (fun r => M.lineOfEdge (M.portEdge r)) oldSame)

/-- The actual native source upper-M2 family has exactly the original
current-state source cardinality, so the original large-M2 branch survives. -/
theorem p1218_actual_fixed_sourceUpperTwo_card
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (U : data.incidence.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    (F.incidence.proposition1218SourceUpperTwoConnections W).card =
      (data.incidence.proposition1218SourceUpperTwoConnections U).card := by
  intro F W
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  have source (a : F.incidence.Atom) :
      F.incidence.proposition1218SourceUpperTwoConnection W a ↔
        M.proposition1218SourceUpperTwoConnection U (atoms a).val := by
    constructor
    · intro old
      have nativeDirection : ∀ x ∈ W.lower, ∀ y ∈ W.upper, ¬ F.incidence.Parent x y := by
        intro x lower y upper parent
        obtain ⟨e, _intact, via⟩ := (p1218_actual_fixed_parent_intact_iff
          data wf regular wf.linePathWellFormed.bondOrientation U.state x y).mp parent
        exact noReverse _ (Finset.mem_filter.mp lower).2 _ (Finset.mem_filter.mp upper).2 ⟨e, via⟩
      have implemented := (proposition1218_sourceUpperTwoConnection_iff
        (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed
        noTwoF W nativeDirection a).mp old
      exact proposition1218_sourceUpperTwoConnection_of_general noTwo
        (p1218_actual_fixed_twoConnection_original data wf regular U a implemented)
    · intro old
      have implemented := (proposition1218_sourceUpperTwoConnection_iff
        wf.linePathWellFormed noTwo U noReverse _).mp old
      exact proposition1218_sourceUpperTwoConnection_of_general noTwoF
        (p1218_actual_fixed_twoConnection_native data wf U a implemented)
  refine Finset.card_bij (fun a _ => (atoms a).val) ?_ ?_ ?_
  · intro a member
    have old := (source a).mp (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨old.1, old⟩
  · intro a _ b _ equal
    exact atoms.injective (Subtype.ext equal)
  · intro a member
    have old := (Finset.mem_filter.mp member).2
    have retained : decide (a ∈ U.stateᶜ) = false := by
      simp only [Finset.mem_compl, proposition1217_upper_subset_state U old.1, not_true_eq_false, decide_false]
    let b := atoms.symm ⟨a, retained⟩
    have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
    have present := (source b).mpr (decoded.symm ▸ old)
    exact ⟨b, Finset.mem_filter.mpr ⟨present.1, present⟩, decoded⟩

end Boltzmann.Molecule.RawIncidence
