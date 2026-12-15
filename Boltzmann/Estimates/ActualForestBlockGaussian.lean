module

public import Boltzmann.Estimates.ActualForestBlockEnergyTransport
public import Boltzmann.Molecule.ActualForestBlockClockTransport
public import Boltzmann.Molecule.ActualForestBlockLinePath
public import Boltzmann.Molecule.AllLineAtomPrefixParentAcyclic
public import Boltzmann.Estimates.ActualAncestorEnergyOnlyPrefactor

/-!
# The Gaussian product on an actual named selected block

Locked arXiv:2408.07818v3, printed90--94, Proposition9.8, especially
(9.90),(9.96) and the alternating blocks of Figure17. The original
selected atomic incoming-pair product is reindexed onto the existing
all-line raw restriction, with its genuine ordered presentation and
unchanged original edge velocities. Local energy is transported, not
supplied anew on the target. Only energy, not momentum, is used.

The Gaussian energy is exactly the original retained side boundary:
inherited ends OR crossing bonds, each counted once. A proof-only
velocity vanishing on empty edges removes artificial charges for the
constructor's synthetic empty lines. It agrees with the literal velocity
at every atomic port, so neither the selected product nor local energy
changes. No empty original line is removed from either raw carrier.

The bottom choice uses descendant counts and local one-parent structure;
the top choice uses ancestor counts and local one-child structure. The
top bound uses the proved energy-only ancestor theorem and whole-end
energy balance, never equality of incoming and outgoing relative speeds.
The common explicit prefactor is at least one for every 0 < gamma <= 1.
Its count product is proved equal to the ORIGINAL surviving descendant
or ancestor count product used by the block clock estimate.

Target line-path well-formedness is derived from the actual connected
forest selection by C1687's line intervals and C1691's full line-path
construction. It is not inferred from source well-formedness for an
arbitrary selected set: one original line can meet a disconnected
selection in several pieces.
Crossing energies remain visible until the actual alternating partition's
boundary theorem removes the appropriate crossings. There is no assumed
target WellFormed, source law, analytic product bound, clock-volume or
log-loss formula, or assertion of the complete forest Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestBlockGaussian

open Classical
open scoped BigOperators

noncomputable section

private def trimmedVelocity {d : ℕ} (M : RawIncidence)
    (velocity : M.Edge → Velocity d) : M.Edge → Velocity d :=
  fun edge => if M.edgeForm edge = .emptyEnd then 0 else velocity edge

private theorem trimmedVelocity_of_incidence {d : ℕ}
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (velocity : M.Edge → Velocity d) {atom : M.Atom} {side : Side} {edge : M.Edge}
    (incident : M.EdgeAtAtomOnSide atom side edge) :
    trimmedVelocity M velocity edge = velocity edge := by
  obtain ⟨port, _atAtom, _atSide, atEdge⟩ :=
    (M.edgeAtAtomOnSide_iff atom side edge).mp incident
  have nonempty : M.edgeForm edge ≠ .emptyEnd := by
    intro empty
    have member := (M.mem_portsOfEdge edge port).mpr atEdge
    rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity empty] at member
    exact Finset.notMem_empty port member
  exact ite_eq_right nonempty

private theorem trimmed_end_energy {d : ℕ}
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (velocity : M.Edge → Velocity d) (side : Side) :
    (∑ edge ∈ M.endEdgesOnSide side, ‖trimmedVelocity M velocity edge‖ ^ 2) =
      ∑ edge ∈ Finset.univ.filter (fun edge : M.Edge =>
        M.IsEndOnSide side edge ∧ ∃ atom, M.EdgeAtAtomOnSide atom side edge),
        ‖velocity edge‖ ^ 2 := by
  have carrier : Finset.univ.filter (fun edge : M.Edge =>
      M.IsEndOnSide side edge ∧ ∃ atom, M.EdgeAtAtomOnSide atom side edge) =
      (M.endEdgesOnSide side).filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom side edge) := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RawIncidence.IsEndOnSide]
  rw [carrier, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge member
  by_cases incident : ∃ atom, M.EdgeAtAtomOnSide atom side edge
  · obtain ⟨atom, atSide⟩ := incident
    rw [ite_eq_left ⟨atom, atSide⟩, trimmedVelocity_of_incidence M path velocity atSide]
  · have empty : M.edgeForm edge = .emptyEnd := by
      rcases ((M.isEndOnSide_iff side edge).mp member).2 with empty | ⟨port, atEdge, atSide⟩
      · exact empty
      · exact False.elim (incident ⟨M.portAtom port,
          (M.edgeAtAtomOnSide_iff _ side edge).mpr
            ⟨port, rfl, atSide, (M.mem_portsOfEdge edge port).mp atEdge⟩⟩)
    rw [ite_eq_right incident]
    change ‖(if M.edgeForm edge = .emptyEnd then (0 : Velocity d) else velocity edge)‖ ^ 2 = 0
    rw [ite_eq_left empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]

private theorem incident_gaussian {d : ℕ}
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (side : Side)
    (branching : match side with
      | .bottom => ∀ {child first second : M.Atom},
          M.Parent first child → M.Parent second child → first = second
      | .top => ∀ {parent first second : M.Atom},
          M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let relatives := match side with
      | .bottom => M.descendantsOf
      | .top => M.ancestorsOf
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let B := (∏ atom : M.Atom, ((relatives atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      (C / Real.sqrt gamma) ^ M.atomCount
    1 ≤ B ∧
      (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp (gamma * ∑ edge ∈ Finset.univ.filter (fun edge : M.Edge =>
          M.IsEndOnSide side edge ∧ ∃ atom, M.EdgeAtAtomOnSide atom side edge),
          ‖velocity edge‖ ^ 2) := by
  let w := trimmedVelocity M velocity
  have bottom (atom : M.Atom) (slot : Fin 2) :
      w ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).bottomEdgeAtSlot slot) :=
    trimmedVelocity_of_incidence M path velocity ((presentations atom).bottomEdgeAtSlot_incidence slot)
  have top (atom : M.Atom) (slot : Fin 2) :
      w ((presentations atom).topEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot) :=
    trimmedVelocity_of_incidence M path velocity ((presentations atom).topEdgeAtSlot_incidence slot)
  have energy (atom : M.Atom) :
      ‖w ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖w ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖w ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖w ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    simpa only [bottom, top] using localEnergy atom
  cases side with
  | bottom =>
      refine ⟨ActualDescendantGaussianProduct.one_le_scaled_descendant_gaussian_prefactor
        M gammaPositive gammaLeOne, ?_⟩
      have estimate := ActualDescendantGaussianProduct.velocity_product_le_descendant_product_scaled_gaussian
        M path acyclic branching presentations w energy gammaPositive gammaLeOne
      have boundary := trimmed_end_energy M path velocity .bottom
      change (∑ edge ∈ M.bottomEndEdges, ‖w edge‖ ^ 2) = _ at boundary
      simpa only [bottom, boundary] using estimate
  | top =>
      refine ⟨ActualAncestorGaussianProduct.one_le_scaled_ancestor_gaussian_prefactor
        M gammaPositive gammaLeOne, ?_⟩
      have estimate := ActualAncestorEnergyOnlyPrefactor.incoming_product_le_ancestor_scaled_gaussian_of_energy
        M path acyclic branching presentations w energy gammaPositive gammaLeOne
      have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
        M path presentations w energy
      have boundary := trimmed_end_energy M path velocity .top
      change (∑ edge ∈ M.topEndEdges, ‖w edge‖ ^ 2) = _ at boundary
      rw [← balance, boundary] at estimate
      simpa only [bottom] using estimate

private theorem named_reachability_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (first last : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).IsDescendant
        (data.allLineAtomPrefixAtomEquivIdentity selected last)
        (data.allLineAtomPrefixAtomEquivIdentity selected first) ↔
      data.incidence.IsDescendant last.1 first.1 := by
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  constructor
  · intro chain
    change Relation.ReflTransGen _ (e first) (e last) at chain
    change Relation.ReflTransGen data.incidence.Parent first.1 last.1
    simpa only [Function.onFun, e, Equiv.symm_apply_apply] using
      chain.lift (fun atom => (e.symm atom).1)
        (fun parent child relation =>
          data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
  · intro chain
    have inside := (ActualForestPathConvexity.isDescendant_iff_restricted_parent
      data.incidence wellFormed.parentAcyclic forest selected connected first last).mp chain
    exact inside.lift e (fun parent child relation =>
      (ActualForestBlockClockTransport.named_parent_iff
        data wellFormed selected parent child).mpr relation)

private theorem named_relative_card
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (side : Side) (atom : RetainedSubmoleculeAtom data selected) :
    let N := data.allLineAtomPrefixRawIncidence selected
    let relatives := match side with
      | .bottom => N.descendantsOf
      | .top => N.ancestorsOf
    let original := match side with
      | .bottom => data.incidence.descendantsIn selected
      | .top => data.incidence.ancestorsIn selected
    (relatives (data.allLineAtomPrefixAtomEquivIdentity selected atom)).card =
      (original atom.1).card := by
  let N := data.allLineAtomPrefixRawIncidence selected
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  cases side with
  | bottom =>
      dsimp only
      symm
      apply Finset.card_bij (fun original member => e ⟨original,
        data.incidence.descendantsIn_subset selected atom.1 member⟩)
      · intro original member
        exact (N.mem_descendantsOf _ _).mpr
          ((named_reachability_iff data wellFormed forest selected connected atom _).mpr
            ((data.incidence.toy_mem_descendantsIn_iff selected atom.1 original).mp member).2)
      · intro first _ second _ equal
        exact congrArg Subtype.val (e.injective equal)
      · intro named member
        refine ⟨(e.symm named).1, ?_, e.apply_symm_apply named⟩
        apply (data.incidence.toy_mem_descendantsIn_iff selected atom.1 _).mpr
        refine ⟨(e.symm named).2, ?_⟩
        apply (named_reachability_iff data wellFormed forest selected connected atom
          (e.symm named)).mp
        simpa only [e, Equiv.apply_symm_apply] using (N.mem_descendantsOf _ _).mp member
  | top =>
      have originalMember (root original : data.incidence.Atom) :
          original ∈ data.incidence.ancestorsIn selected root ↔
            original ∈ selected ∧ data.incidence.IsAncestor original root := by
        rw [data.incidence.mem_ancestorsIn, data.incidence.isAncestor_iff_eq_or_precedes]
        exact and_congr Iff.rfl (or_congr eq_comm Iff.rfl)
      dsimp only
      symm
      apply Finset.card_bij (fun original member => e ⟨original,
        data.incidence.ancestorsIn_subset selected atom.1 member⟩)
      · intro original member
        exact (N.mem_ancestorsOf _ _).mpr
          ((named_reachability_iff data wellFormed forest selected connected _ atom).mpr
            ((originalMember atom.1 original).mp member).2)
      · intro first _ second _ equal
        exact congrArg Subtype.val (e.injective equal)
      · intro named member
        refine ⟨(e.symm named).1, ?_, e.apply_symm_apply named⟩
        apply (originalMember atom.1 _).mpr
        refine ⟨(e.symm named).2, ?_⟩
        apply (named_reachability_iff data wellFormed forest selected connected
          (e.symm named) atom).mp
        simpa only [e, Equiv.apply_symm_apply, RawIncidence.IsAncestor,
          RawIncidence.IsDescendant] using (N.mem_ancestorsOf _ _).mp member

/-- The Gaussian and projected-clock factors use exactly the same
original surviving descendant/ancestor counts, not a supplied alignment. -/
theorem named_count_product_eq_original
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected) (side : Side) :
    let N := data.allLineAtomPrefixRawIncidence selected
    let relatives := match side with
      | .bottom => N.descendantsOf
      | .top => N.ancestorsOf
    let original := match side with
      | .bottom => data.incidence.descendantsIn selected
      | .top => data.incidence.ancestorsIn selected
    (∏ atom : N.Atom, ((relatives atom).card : ℝ)) =
      ∏ atom ∈ selected, ((original atom).card : ℝ) := by
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  dsimp only
  trans ∏ atom : RetainedSubmoleculeAtom data selected,
    (((match side with
      | .bottom => data.incidence.descendantsIn selected
      | .top => data.incidence.ancestorsIn selected) atom.1).card : ℝ)
  · refine Fintype.prod_equiv e.symm _ _ ?_
    intro atom
    have counts := named_relative_card data wellFormed forest selected connected side (e.symm atom)
    dsimp only at counts
    cases side <;>
      simpa only [e, Equiv.apply_symm_apply] using congrArg (fun count : ℕ => (count : ℝ)) counts
  · exact Finset.prod_coe_sort selected (fun atom =>
      (((match side with
        | .bottom => data.incidence.descendantsIn selected
        | .top => data.incidence.ancestorsIn selected) atom).card : ℝ))

/-- The literal original selected pair product has the named actual block
Gaussian prefactor and exact original inherited-or-crossing boundary energy.
The branch hypothesis concerns only original atoms IN this selection; it
does not require a globally one-parent or globally one-child molecule. -/
theorem original_product_le_named_block_gaussian {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (side : Side)
    (branching : match side with
      | .bottom => ∀ {child first second : RetainedSubmoleculeAtom data selected},
          data.incidence.Parent first.1 child.1 → data.incidence.Parent second.1 child.1 →
            first = second
      | .top => ∀ {parent first second : RetainedSubmoleculeAtom data selected},
          data.incidence.Parent parent.1 first.1 → data.incidence.Parent parent.1 second.1 →
            first = second)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom ∈ selected,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let relatives := match side with
      | .bottom => data.incidence.descendantsIn selected
      | .top => data.incidence.ancestorsIn selected
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let B := (∏ atom ∈ selected, ((relatives atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      (C / Real.sqrt gamma) ^ selected.card
    1 ≤ B ∧
      (∏ atom ∈ selected, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp (gamma *
          ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
            (data.incidence.IsEndOnSide side edge.1 ∨
                BondCrossesAtomSubmolecule data selected edge.1) ∧
              ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1),
            ‖velocity edge.1‖ ^ 2) := by
  let N := data.allLineAtomPrefixRawIncidence selected
  let names := data.allLineAtomPrefixAtomEquivIdentity selected
  let family := data.allLineAtomPrefixBranchPresentationFamily selected presentations
  let v := ActualForestBlockEnergyTransport.selectedVelocity data wellFormed selected velocity
  have targetLinePath : N.LinePathWellFormed :=
    ActualForestBlockLinePath.allLineAtomPrefixRawIncidence_linePathWellFormed_of_connected_forest
      data wellFormed forest selected connected
  have acyclic : N.ParentAcyclic :=
    data.allLineAtomPrefixRawIncidence_parentAcyclic selected wellFormed.parentAcyclic
  have namedBranching : match side with
      | .bottom => ∀ {child first second : N.Atom},
          N.Parent first child → N.Parent second child → first = second
      | .top => ∀ {parent first second : N.Atom},
          N.Parent parent first → N.Parent parent second → first = second := by
    cases side with
    | bottom =>
        intro child first second firstParent secondParent
        apply names.symm.injective
        exact branching
          (data.allLineAtomPrefixRawIncidence_parent_decode selected first child firstParent)
          (data.allLineAtomPrefixRawIncidence_parent_decode selected second child secondParent)
    | top =>
        intro parent first second firstChild secondChild
        apply names.symm.injective
        exact branching
          (data.allLineAtomPrefixRawIncidence_parent_decode selected parent first firstChild)
          (data.allLineAtomPrefixRawIncidence_parent_decode selected parent second secondChild)
  have energy (atom : N.Atom) :
      ‖v ((family atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((family atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).topEdgeAtSlot 1)‖ ^ 2 :=
    (ActualForestBlockEnergyTransport.local_energy_and_relative_speed
      data wellFormed selected presentations velocity localEnergy atom).1
  have product : (∏ atom : N.Atom,
      (1 + ‖v ((family atom).bottomEdgeAtSlot 0) - v ((family atom).bottomEdgeAtSlot 1)‖)) =
      ∏ atom ∈ selected, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖) := by
    calc
      _ = ∏ atom : RetainedSubmoleculeAtom data selected,
          (1 + ‖velocity ((presentations atom.1).bottomEdgeAtSlot 0) -
            velocity ((presentations atom.1).bottomEdgeAtSlot 1)‖) := by
        refine Fintype.prod_equiv names.symm _ _ ?_
        intro atom
        exact congrArg (fun value : ℝ => 1 + value)
          (ActualForestBlockEnergyTransport.local_energy_and_relative_speed
            data wellFormed selected presentations velocity localEnergy atom).2
      _ = _ := Finset.prod_coe_sort selected (fun atom =>
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖))
  have atomCount : N.atomCount = selected.card := by
    calc
      _ = Fintype.card N.Atom := by
        simpa only [RawIncidence.atomFinset, Finset.card_univ] using N.card_atomFinset.symm
      _ = Fintype.card (RetainedSubmoleculeAtom data selected) := Fintype.card_congr names.symm
      _ = _ := Fintype.card_coe selected
  have boundary :
      (∑ edge ∈ Finset.univ.filter (fun edge : N.Edge =>
        N.IsEndOnSide side edge ∧ ∃ atom, N.EdgeAtAtomOnSide atom side edge), ‖v edge‖ ^ 2) =
      ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
        (data.incidence.IsEndOnSide side edge.1 ∨
            BondCrossesAtomSubmolecule data selected edge.1) ∧
          ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1),
        ‖velocity edge.1‖ ^ 2 := by
    convert ActualForestBlockEnergyTransport.incident_side_boundary_energy
      data wellFormed selected side velocity using 1 <;> congr!
  have result := incident_gaussian N targetLinePath acyclic side
    (by cases side <;> exact namedBranching) family v energy
    gammaPositive gammaLeOne
  have counts := named_count_product_eq_original data wellFormed forest selected connected side
  dsimp only at counts
  dsimp only at result ⊢
  cases side <;> dsimp only at counts result ⊢
  · change (∏ atom : N.Atom, ((N.descendantsOf atom).card : ℝ)) = _ at counts
    rw [counts] at result
    simpa only [atomCount, product, boundary] using result
  · change (∏ atom : N.Atom, ((N.ancestorsOf atom).card : ℝ)) = _ at counts
    rw [counts] at result
    simpa only [atomCount, product, boundary] using result

end

end Boltzmann.Molecule.ActualForestBlockGaussian
