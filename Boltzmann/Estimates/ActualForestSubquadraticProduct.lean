module

public import Boltzmann.Estimates.ActualAncestorSubquadraticProduct
public import Boltzmann.Estimates.ActualForestGaussianProduct

/-!
# Literal subquadratic velocity product on the actual forest blocks

Locked arXiv:2408.07818v3, printed92--94, equation(9.96).
The energy-only descendant and ancestor estimates retain the literal 4/3
end exponent. No Gaussian absorption or momentum hypothesis is used.
The selected raw incidence, local energy, incoming pair, count product
and incident boundary are all transported through the existing actual
naming, with target line-path well-formedness derived from forest geometry.

The controlled-side boundary invariant excludes crossing bonds. Disjoint
blocks charge each original incident end at most once on each side; only
then are isolated original empty ends added by nonnegative enlargement.
Thus the final exponent is on ALL original bottom and top ends, and the
prefactor uses precisely the existing blockClockFactor of the SAME pieces
as the projected clock estimate.

The first public endpoint consumes those same actual pieces. The final
endpoint constructs them from the existing alternating forest theorem,
before dimension and velocities, with no supplied partition or analytic
bound. Recollision deletion and the multilayer assembly remain separate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestSubquadraticProduct

open Classical
open scoped BigOperators
open ActualAlternatingForestPartition ActualAlternatingForestOriginalBoundary
open ActualForestGaussianProduct (blockClockFactor)

noncomputable section

attribute [local instance] Classical.propDecidable

private def controlledSide (upwards : Bool) : Side :=
  if upwards then .top else .bottom

private def incidentOriginalEnds (M : RawIncidence)
    (entry : Bool × Finset M.Atom) : Finset M.Edge :=
  (M.endEdgesOnSide (controlledSide entry.1)).filter fun edge =>
    ∃ atom ∈ entry.2, M.EdgeAtAtomOnSide atom (controlledSide entry.1) edge

private theorem controlled_crossing_impossible
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (entry : Bool × Finset data.incidence.Atom) (boundary : OriginalBoundary data.incidence entry)
    {inside : data.incidence.Atom} (insideMember : inside ∈ entry.2)
    {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide inside (controlledSide entry.1) edge) :
    ¬ BondCrossesAtomSubmolecule data entry.2 edge := by
  intro crossing
  obtain ⟨port, portMember, omitted⟩ := crossing.2.2
  have portEdge : data.incidence.portEdge port = edge :=
    (data.incidence.mem_portsOfEdge edge port).mp portMember
  have omittedIncident : data.incidence.EdgeAtAtomOnSide
      (data.incidence.portAtom port) (data.incidence.portSide port) edge :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, portEdge⟩
  have notSameSide : data.incidence.portSide port ≠ controlledSide entry.1 := by
    intro same
    rw [same] at omittedIncident
    have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      incident omittedIncident
    exact omitted (equal ▸ insideMember)
  rcases entry with ⟨upwards, selected⟩
  cases upwards with
  | false =>
      have portSide : data.incidence.portSide port = .top := by
        cases side : data.incidence.portSide port with
        | bottom => exact False.elim (notSameSide side)
        | top => rfl
      rw [portSide] at omittedIncident
      have via : data.incidence.ParentVia edge inside (data.incidence.portAtom port) :=
        ⟨crossing.1, incident, omittedIncident⟩
      have reverse : data.incidence.ParentVia edge (data.incidence.portAtom port) inside :=
        boundary inside insideMember _ omitted edge (Or.inl via)
      have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident reverse.2.1
      exact omitted (equal ▸ insideMember)
  | true =>
      have portSide : data.incidence.portSide port = .bottom := by
        cases side : data.incidence.portSide port with
        | bottom => rfl
        | top => exact False.elim (notSameSide side)
      rw [portSide] at omittedIncident
      have via : data.incidence.ParentVia edge (data.incidence.portAtom port) inside :=
        ⟨crossing.1, omittedIncident, incident⟩
      have reverse : data.incidence.ParentVia edge inside (data.incidence.portAtom port) :=
        boundary inside insideMember _ omitted edge (Or.inr via)
      have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident reverse.2.2
      exact omitted (equal ▸ insideMember)

private theorem named_boundary_sum_eq_original
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (entry : Bool × Finset data.incidence.Atom) (boundary : OriginalBoundary data.incidence entry)
    (velocity : data.incidence.Edge → Velocity d) :
    (∑ edge : RetainedSubmoleculeEdge data entry.2,
      if (data.incidence.IsEndOnSide (controlledSide entry.1) edge.1 ∨
          BondCrossesAtomSubmolecule data entry.2 edge.1) ∧
          ∃ atom ∈ entry.2, data.incidence.EdgeAtAtomOnSide atom (controlledSide entry.1) edge.1
      then ‖velocity edge.1‖ ^ (4 / 3 : ℝ) else 0) =
      ∑ edge ∈ incidentOriginalEnds data.incidence entry, ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun edge _ => edge.1) ?_ ?_ ?_ ?_
  · intro edge member
    obtain ⟨_, endsOrCrossing, atom, atomMember, incident⟩ := Finset.mem_filter.mp member
    have ends : data.incidence.IsEndOnSide (controlledSide entry.1) edge.1 :=
      endsOrCrossing.resolve_right
        (controlled_crossing_impossible data wellFormed entry boundary atomMember incident)
    exact Finset.mem_filter.mpr ⟨ends, atom, atomMember, incident⟩
  · intro first _ second _ equal
    exact Subtype.ext equal
  · intro edge member
    obtain ⟨ends, atom, atomMember, incident⟩ := Finset.mem_filter.mp member
    obtain ⟨port, portAtom, _portSide, portEdge⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    have meets : EdgeMeetsAtomSubmolecule data entry.2 edge :=
      ⟨port, portEdge, portAtom.symm ▸ atomMember⟩
    refine ⟨⟨edge, meets⟩, Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ _, Or.inl ends, atom, atomMember, incident⟩
  · intro edge _
    rfl

private theorem same_side_ends_disjoint
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (pieces : Finset (Bool × Finset M.Atom))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd) (upwards : Bool) :
    Set.PairwiseDisjoint (↑(pieces.filter fun entry => entry.1 = upwards) : Set (Bool × Finset M.Atom))
      (incidentOriginalEnds M) := by
  intro first firstMem second secondMem different
  apply Finset.disjoint_left.mpr
  intro edge firstEdge secondEdge
  obtain ⟨firstIn, firstSide⟩ := Finset.mem_filter.mp firstMem
  obtain ⟨secondIn, secondSide⟩ := Finset.mem_filter.mp secondMem
  obtain ⟨_, firstAtom, firstAtomMem, firstIncident⟩ := Finset.mem_filter.mp firstEdge
  obtain ⟨_, secondAtom, secondAtomMem, secondIncident⟩ := Finset.mem_filter.mp secondEdge
  rw [firstSide] at firstIncident
  rw [secondSide] at secondIncident
  have equal := hpath.eq_atom_of_edgeAtAtomOnSide firstIncident secondIncident
  exact (Finset.disjoint_left.mp (disjoint firstIn secondIn different))
    firstAtomMem (equal.symm ▸ secondAtomMem)

private theorem original_boundary_energy_sum_le
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (pieces : Finset (Bool × Finset M.Atom))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd)
    (velocity : M.Edge → Velocity d) :
    (∑ entry ∈ pieces, ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
      (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        ∑ edge ∈ M.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  have bySide : ∀ upwards : Bool,
      (∑ entry ∈ pieces.filter (fun entry => entry.1 = upwards),
        ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
        ∑ edge ∈ M.endEdgesOnSide (controlledSide upwards), ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
    intro upwards
    rw [← Finset.sum_biUnion (same_side_ends_disjoint M hpath pieces disjoint upwards)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro edge member
      obtain ⟨entry, entryMem, edgeMem⟩ := Finset.mem_biUnion.mp member
      have sideEqual := (Finset.mem_filter.mp entryMem).2
      have ends := (Finset.mem_filter.mp edgeMem).1
      simpa only [sideEqual] using ends
    · intro edge _ _
      exact Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ = ∑ upwards : Bool, ∑ entry ∈ pieces.filter (fun entry => entry.1 = upwards),
          ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ (4 / 3 : ℝ) :=
      (Finset.sum_fiberwise pieces Prod.fst _).symm
    _ ≤ ∑ upwards : Bool,
        ∑ edge ∈ M.endEdgesOnSide (controlledSide upwards), ‖velocity edge‖ ^ (4 / 3 : ℝ) :=
      Finset.sum_le_sum (fun upwards _ => bySide upwards)
    _ = _ := by simp [controlledSide, RawIncidence.bottomEndEdges,
        RawIncidence.topEndEdges, add_comm]

private theorem incident_side_boundary_subquadratic {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data) (side : Side)
    (velocity : data.incidence.Edge → Velocity d) :
    let target := data.allLineAtomPrefixRawIncidence selected
    let v := ActualForestBlockEnergyTransport.selectedVelocity data wellFormed selected velocity
    (∑ edge ∈ Finset.univ.filter (fun edge : target.Edge =>
      target.IsEndOnSide side edge ∧ ∃ atom, target.EdgeAtAtomOnSide atom side edge), ‖v edge‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
        (data.incidence.IsEndOnSide side edge.1 ∨ BondCrossesAtomSubmolecule data selected edge.1) ∧
          ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1), ‖velocity edge.1‖ ^ (4 / 3 : ℝ) := by
  let target := data.allLineAtomPrefixRawIncidence selected
  dsimp only
  symm
  apply Finset.sum_bij (fun edge _ => data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge))
  · intro edge member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ActualForestBlockEnergyTransport.retained_side_boundary_iff data selected side edge).mpr (Finset.mem_filter.mp member).2⟩
  · intro first _ second _ equal
    exact Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal)
  · intro namedEdge member
    obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective namedEdge
    cases edge with
    | inl retained =>
        exact ⟨retained, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ActualForestBlockEnergyTransport.retained_side_boundary_iff data selected side retained).mp (Finset.mem_filter.mp member).2⟩, rfl⟩
    | inr empty =>
        obtain ⟨atom, atSide⟩ := (Finset.mem_filter.mp member).2.2
        obtain ⟨namedPort, _atAtom, _side, atEdge⟩ :=
          (target.edgeAtAtomOnSide_iff atom side _).mp atSide
        obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective namedPort
        rw [data.allLineAtomPrefixRawIncidence_portEdge_naming] at atEdge
        cases (data.allLineAtomPrefixEdgeEquivIdentity selected).injective atEdge
  · intro edge _
    have same := congrArg Prod.snd (data.allLineAtomPrefixRealAssociatedState_retained
      wellFormed selected (fun original => ((0 : Position d), velocity original), fun _ => 0) edge)
    exact congrArg (fun value : Velocity d => ‖value‖ ^ (4 / 3 : ℝ)) same.symm

private theorem incident_subquadratic {d : ℕ}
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
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let relatives := match side with
      | .bottom => M.descendantsOf
      | .top => M.ancestorsOf
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((relatives atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        c ^ M.atomCount * Real.exp (c *
          ∑ edge ∈ Finset.univ.filter (fun edge : M.Edge =>
            M.IsEndOnSide side edge ∧ ∃ atom, M.EdgeAtAtomOnSide atom side edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  have carrier : Finset.univ.filter (fun edge : M.Edge =>
      M.IsEndOnSide side edge ∧ ∃ atom, M.EdgeAtAtomOnSide atom side edge) =
      (M.endEdgesOnSide side).filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom side edge) := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RawIncidence.IsEndOnSide]
  dsimp only
  rw [carrier]
  cases side with
  | bottom =>
      exact ActualDescendantVelocityProduct.velocity_product_le_incident_descendant_product_exp
        M path acyclic branching presentations velocity localEnergy
  | top =>
      exact ActualAncestorSubquadraticProduct.incoming_product_le_incident_ancestor_product_exp_of_energy
        M path acyclic branching presentations velocity localEnergy

private theorem original_product_le_named_block_subquadratic {d : ℕ}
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
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let relatives := match side with
      | .bottom => data.incidence.descendantsIn selected
      | .top => data.incidence.ancestorsIn selected
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let B := (∏ atom ∈ selected, ((relatives atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      c ^ selected.card
    (∏ atom ∈ selected, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      B * Real.exp (c *
        ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
          (data.incidence.IsEndOnSide side edge.1 ∨
              BondCrossesAtomSubmolecule data selected edge.1) ∧
            ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1),
          ‖velocity edge.1‖ ^ (4 / 3 : ℝ)) := by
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
        N.IsEndOnSide side edge ∧ ∃ atom, N.EdgeAtAtomOnSide atom side edge), ‖v edge‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
        (data.incidence.IsEndOnSide side edge.1 ∨
            BondCrossesAtomSubmolecule data selected edge.1) ∧
          ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1),
        ‖velocity edge.1‖ ^ (4 / 3 : ℝ) := by
    exact incident_side_boundary_subquadratic data wellFormed selected side velocity
  have result := incident_subquadratic N targetLinePath acyclic side
    (by cases side <;> exact namedBranching) family v energy
  have counts := ActualForestBlockGaussian.named_count_product_eq_original data wellFormed forest selected connected side
  dsimp only at counts
  dsimp only at result ⊢
  cases side <;> dsimp only at counts result ⊢
  · change (∏ atom : N.Atom, ((N.descendantsOf atom).card : ℝ)) = _ at counts
    rw [counts] at result
    simpa only [atomCount, product, boundary] using result
  · change (∏ atom : N.Atom, ((N.ancestorsOf atom).card : ℝ)) = _ at counts
    rw [counts] at result
    simpa only [atomCount, product, boundary] using result

/-- Equation(9.96) with its literal 4/3 exponent on the SAME actual
pieces as the clock estimate. The count product is the existing original
blockClockFactor; disjoint cover gives exactly the original atom count. -/
theorem subquadratic_product_on_same_partition
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (pieces : Finset (Bool × Finset data.incidence.Atom))
    (cover : pieces.biUnion Prod.snd = Finset.univ)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd)
    (properties : ∀ entry ∈ pieces, BlockProperties data.incidence entry)
    (boundaries : ∀ entry ∈ pieces, OriginalBoundary data.incidence entry)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    (∏ atom : data.incidence.Atom,
      (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ entry ∈ pieces, blockClockFactor data.incidence entry) ^ (5 / 6 : ℝ) *
        c ^ data.incidence.atomCount *
        Real.exp (c * ((∑ edge ∈ data.incidence.bottomEndEdges,
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
          ∑ edge ∈ data.incidence.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let blockB := fun entry : Bool × Finset data.incidence.Atom =>
    blockClockFactor data.incidence entry ^ (5 / 6 : ℝ) * c ^ entry.2.card
  let blockWeight := fun entry : Bool × Finset data.incidence.Atom =>
    ∑ edge ∈ incidentOriginalEnds data.incidence entry, ‖velocity edge‖ ^ (4 / 3 : ℝ)
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have countNonnegative (entry : Bool × Finset data.incidence.Atom) :
      0 ≤ blockClockFactor data.incidence entry :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have blockNonnegative (entry : Bool × Finset data.incidence.Atom) : 0 ≤ blockB entry :=
    mul_nonneg (Real.rpow_nonneg (countNonnegative entry) _) (pow_nonneg cNonnegative _)
  have blockEstimate : ∀ entry ∈ pieces,
      (∏ atom ∈ entry.2, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        blockB entry * Real.exp (c * blockWeight entry) := by
    intro entry member
    have branching : match controlledSide entry.1 with
        | .bottom => ∀ {child first second : RetainedSubmoleculeAtom data entry.2},
            data.incidence.Parent first.1 child.1 → data.incidence.Parent second.1 child.1 →
              first = second
        | .top => ∀ {parent first second : RetainedSubmoleculeAtom data entry.2},
            data.incidence.Parent parent.1 first.1 → data.incidence.Parent parent.1 second.1 →
              first = second := by
      rcases entry with ⟨upwards, selected⟩
      cases upwards <;> exact (properties _ member).2.2
    have result := original_product_le_named_block_subquadratic data wellFormed forest
      entry.2 (properties entry member).2.1 (controlledSide entry.1) branching
      presentations velocity (fun atom _ => localEnergy atom)
    dsimp only at result ⊢
    rw [Finset.sum_filter,
      named_boundary_sum_eq_original data wellFormed entry (boundaries entry member) velocity]
      at result
    rcases entry with ⟨upwards, selected⟩
    cases upwards <;> exact result
  have weightSum := original_boundary_energy_sum_le data.incidence wellFormed.linePathWellFormed
    pieces disjoint velocity
  have exponent : (∑ entry ∈ pieces, c * blockWeight entry) ≤
      c * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        ∑ edge ∈ data.incidence.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left weightSum cNonnegative
  have atomCard : Fintype.card data.incidence.Atom = data.incidence.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using data.incidence.card_atomFinset
  have totalAtoms : (∑ entry ∈ pieces, entry.2.card) = data.incidence.atomCount := by
    rw [← Finset.card_biUnion disjoint, cover, Finset.card_univ, atomCard]
  have prefactor : (∏ entry ∈ pieces, blockB entry) =
      (∏ entry ∈ pieces, blockClockFactor data.incidence entry) ^ (5 / 6 : ℝ) *
        c ^ data.incidence.atomCount := by
    dsimp only [blockB]
    rw [Finset.prod_mul_distrib,
      Real.finsetProd_rpow pieces (blockClockFactor data.incidence) (fun entry _ => countNonnegative entry),
      Finset.prod_pow_eq_pow_sum, totalAtoms]
  calc
    _ = ∏ entry ∈ pieces, ∏ atom ∈ entry.2,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖) := by
      rw [← Finset.prod_biUnion disjoint, cover]
    _ ≤ ∏ entry ∈ pieces, blockB entry * Real.exp (c * blockWeight entry) :=
      Finset.prod_le_prod₀
        (fun entry _ => Finset.prod_nonneg (fun _ _ => add_nonneg zero_le_one (norm_nonneg _)))
        blockEstimate
    _ = (∏ entry ∈ pieces, blockB entry) *
        Real.exp (∑ entry ∈ pieces, c * blockWeight entry) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    _ ≤ (∏ entry ∈ pieces, blockB entry) *
        Real.exp (c * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
          ∑ edge ∈ data.incidence.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent)
        (Finset.prod_nonneg (fun entry _ => blockNonnegative entry))
    _ = _ := by rw [prefactor]

/-- The actual forest partition is constructed before dimension and
velocities. Its original boundary and clock-factor identities are retained
for subsequent use on these very same pieces; only local energy is input. -/
theorem exists_partition_subquadratic_product
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ pieces : Finset (Bool × Finset data.incidence.Atom),
      pieces.biUnion Prod.snd = Finset.univ ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd ∧
      (∀ entry ∈ pieces, BlockProperties data.incidence entry ∧ OriginalBoundary data.incidence entry) ∧
      ∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d),
        (∀ atom : data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
        (∏ atom : data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          (∏ entry ∈ pieces, blockClockFactor data.incidence entry) ^ (5 / 6 : ℝ) *
            c ^ data.incidence.atomCount *
            Real.exp (c * ((∑ edge ∈ data.incidence.bottomEndEdges,
              ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
              ∑ edge ∈ data.incidence.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ))) := by
  obtain ⟨pieces, cover, disjoint, geometry⟩ :=
    exists_partition_with_original_boundary data.incidence wellFormed.parentAcyclic forest
  refine ⟨pieces, cover, disjoint, ?_, ?_⟩
  · intro entry member
    exact ⟨(geometry entry member).1, (geometry entry member).2.1⟩
  · intro d velocity localEnergy
    exact subquadratic_product_on_same_partition data wellFormed forest pieces cover disjoint
      (fun entry member => (geometry entry member).1)
      (fun entry member => (geometry entry member).2.1) presentations velocity localEnergy

end

end Boltzmann.Molecule.ActualForestSubquadraticProduct
