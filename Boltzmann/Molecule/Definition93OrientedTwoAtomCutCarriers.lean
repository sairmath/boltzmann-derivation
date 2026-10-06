module

public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Actual two-atom cut carriers and the literal oriented bond reader

Locked paper: arXiv:2408.07818v3, Proposition 9.3 and its proof,
printed pages 78--79. This is a finite-carrier part of the literal j=2
case, not a symmetry reduction from an arbitrary 33A molecule.

Selecting F in the exact two-atom carrier {F,G} gives two actual one-atom
outputs. If the original has no empty edges, neither output acquires an
empty spectator, and its actual bottom ends are exactly its two ordered
bottom slots. A unique original bond makes the affected-bond diagonal
automatic for EVERY original phase assignment. Thus the existing original
reader and genuine output presentations preserve both ordered phase pairs
and the signed clocks. In the supplied literal F.bottom1 = G.top(slot)
orientation, the two actual output slots read the SAME original bond phase.

No C/O restriction, regularity, radius or source-measure premise is needed
for these finite statements. The precise free-output fixed-end singleton
and fixed-output fixed-iff-top classification remain separate obligations;
they are NOT supplied as assumptions or claimed proved here. No singular
measure composition, general orientation symmetry or Proposition 9.3
closure follows from this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomCutCarriers

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutArity GeneralCutLinePath GeneralCutPhaseReader
open GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

private theorem output_original_atom
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (side : Bool)
    (atom : (generalCutOutputData data wellFormed {F} side).incidence.Atom) :
    (generalCutOutputAtomEquiv data wellFormed {F} side atom).val =
      (cond side F G) := by
  cases side with
  | false =>
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false atom).property
    rcases exhaustive
        (generalCutOutputAtomEquiv data wellFormed {F} false atom).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  | true =>
    exact Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)

/-- Both actual complete-component outputs contain exactly one atom.
Their exact atom decoder, rather than an unrelated finite naming, is used
to prove the count. No connectedness or absence of empty edges is inferred. -/
theorem actual_output_atomCount
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (side : Bool) :
    (generalCutOutputData data wellFormed {F} side).incidence.atomCount = 1 := by
  let original : {atom : data.incidence.Atom // decide (atom ∈ ({F} : Finset _)) = side} :=
    ⟨match side with | true => F | false => G, by
      cases side <;> simp [Ne.symm different]⟩
  let chosen := (generalCutOutputAtomEquiv data wellFormed {F} side).symm original
  have cardinal : Fintype.card
      (generalCutOutputData data wellFormed {F} side).incidence.Atom = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨chosen, ?_⟩
    intro atom
    apply (generalCutOutputAtomEquiv data wellFormed {F} side).injective
    apply Subtype.ext
    exact (output_original_atom data wellFormed F G exhaustive side atom).trans
      (output_original_atom data wellFormed F G exhaustive side chosen).symm
  simpa only [Identity.card] using cardinal

private theorem output_no_empty
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    (generalCutOutputData data wellFormed selection side).incidence.edgeForm edge ≠ .emptyEnd := by
  have whole : ∀ cutEdge : (generalCutData data wellFormed selection).incidence.Edge,
      (generalCutData data wellFormed selection).incidence.edgeForm cutEdge ≠ .emptyEnd := by
    intro cutEdge
    obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
      (generalCutEdgeNaming wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection).surjective cutEdge
    · change (generalCutRaw wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection).edgeForm
          (generalCutEdgeNaming wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection (Sum.inl untouched)) ≠ .emptyEnd
      rw [generalCutRaw_untouched_edgeForm]
      exact noEmpty untouched.val
    · exact generalCutRaw_affected_not_empty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass localEdge
  intro empty
  exact whole (generalCutOutputEdgeEquiv data wellFormed selection side edge).val
    ((generalCutOutputEdgeEquiv_edgeForm data wellFormed selection side edge).trans empty)

theorem single_atom_bottom_shape
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (presentation : M.Definition73AtomBranchPresentation atom) (edge : M.Edge) :
    M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1 := by
  have notBond (other : M.Edge) : M.edgeForm other ≠ .bond := by
    intro form
    let bond : M.BondEdge := ⟨other, form⟩
    have parent : M.Parent (hpath.bondOrientation.parentAtom bond)
        (hpath.bondOrientation.childAtom bond) :=
      ⟨other, hpath.bondOrientation.parentVia_endpoints bond⟩
    exact hacyclic.parent_ne parent
      ((onlyAtom _).trans (onlyAtom _).symm)
  have endMember (other : M.Edge) : other ∈ M.endEdges := by
    rw [M.mem_endEdges]
    cases form : M.edgeForm other with
    | bond => exact False.elim (notBond other form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => simp
  constructor
  · intro bottom
    rcases ((M.isBottomEnd_iff edge).mp bottom).2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have portMember := (M.mem_bottomPortsAt atom port).mpr ⟨onlyAtom _, side⟩
      have incident := (M.mem_portsOfEdge edge port).mp member
      rcases presentation.bottom_exhaustive port portMember with first | second
      · exact Or.inl (incident.symm.trans (congrArg M.portEdge first))
      · exact Or.inr (incident.symm.trans (congrArg M.portEdge second))
  · rintro (rfl | rfl)
    · exact (M.isBottomEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.bottomFirst,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomFirst_mem).2⟩⟩
    · exact (M.isBottomEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.bottomSecond,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_bottomPortsAt atom _).mp presentation.bottomSecond_mem).2⟩⟩

/-- With the explicit original no-empty premise, each actual output has
precisely its two genuine bottom slots. Empty components are not silently
discarded: their absence is transported through the actual cut carrier. -/
theorem actual_output_bottom_shape
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (side : Bool)
    (atom : (generalCutOutputData data wellFormed {F} side).incidence.Atom)
    (presentation : (generalCutOutputData data wellFormed {F} side).incidence.Definition73AtomBranchPresentation atom)
    (edge : (generalCutOutputData data wellFormed {F} side).incidence.Edge) :
    (generalCutOutputData data wellFormed {F} side).incidence.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1 := by
  have onlyAtom : ∀ other : (generalCutOutputData data wellFormed {F} side).incidence.Atom,
      other = atom := by
    intro other
    apply (generalCutOutputAtomEquiv data wellFormed {F} side).injective
    apply Subtype.ext
    exact (output_original_atom data wellFormed F G exhaustive side other).trans
      (output_original_atom data wellFormed F G exhaustive side atom).symm
  exact single_atom_bottom_shape
    (generalCutOutputData_wellFormed data wellFormed {F} side).linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed {F} side).parentAcyclic atom onlyAtom
    (output_no_empty data wellFormed {F} noEmpty side) presentation edge

private theorem single_bond_diagonal
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (bond : M.Edge)
    (uniqueBond : ∀ edge : M.Edge, M.edgeForm edge = .bond → edge = bond)
    {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M) :
    OriginalAffectedBondDiagonal hpath selection d phases := by
  intro edgeClass first second
  rw [uniqueBond first.val.val first.val.property,
    uniqueBond second.val.val second.val.property]

/-- The actual original reader followed by the genuine component reader
preserves both ordered local phase pairs and the signed clock, pointwise
for all original states. The single-bond geometry proves the diagonal;
no contact support or almost-everywhere hypothesis is supplied. -/
theorem actual_output_original_phasePairs
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let wholeState := generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state
    let outputPresentation := generalCutOutputBranchPresentationFamily
      data wellFormed selection side wholePresentations atom
    let outputState := generalCutOutputState data wellFormed selection side wholeState
    let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
    outputPresentation.incomingPhasePair outputState.1 =
        (presentations originalAtom).incomingPhasePair state.1 ∧
      outputPresentation.outgoingPhasePair outputState.1 =
        (presentations originalAtom).outgoingPhasePair state.1 ∧
      outputState.2 atom = state.2 originalAtom := by
  dsimp only
  have cutPairs := generalCutOutput_phasePairs data wellFormed selection side
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations)
    (generalCutOriginalState wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection state) atom
  have originalPairs := generalCutOriginalBranchPresentation_phasePairs
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
    (presentations (generalCutOutputAtomEquiv data wellFormed selection side atom).val)
    state.1 (single_bond_diagonal wellFormed.linePathWellFormed selection bond uniqueBond state.1)
  exact ⟨cutPairs.1.trans originalPairs.1, cutPairs.2.trans originalPairs.2, rfl⟩

/-- Literal j=2 bond readback on the independently constructed free and
fixed outputs. The supplied equation retains the original bottom/top
orientation and ordered labels; it is not inferred from a 33A class. -/
theorem oriented_j2_same_bond_phase
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wellFormed {F} false).incidence.Atom) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let wholeState := generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} state
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    let fixedPresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations fixedAtom
    let freeState := generalCutOutputState data wellFormed {F} true wholeState
    let fixedState := generalCutOutputState data wellFormed {F} false wholeState
    freeState.1 (freePresentation.bottomEdgeAtSlot 1) = state.1 bond ∧
      fixedState.1 (fixedPresentation.topEdgeAtSlot slot) = state.1 bond := by
  dsimp only
  have freePairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations true state freeAtom
  have fixedPairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations false state fixedAtom
  have freeDecode := output_original_atom data wellFormed F G exhaustive true freeAtom
  have fixedDecode := output_original_atom data wellFormed F G exhaustive false fixedAtom
  dsimp only at freePairs fixedPairs freeDecode fixedDecode
  rw [freeDecode] at freePairs
  rw [fixedDecode] at fixedPairs
  constructor
  · have phase := congrArg Prod.snd freePairs.1
    change _ = state.1 ((presentations F).bottomEdgeAtSlot 1) at phase
    exact phase.trans (congrArg state.1 firstBond)
  · have phase := congrArg (fun pair => definition73PhasePairAtSlot pair slot) fixedPairs.2.1
    have slotRead {N : RawIncidence} {atom : N.Atom}
        (presentation : N.Definition73AtomBranchPresentation atom)
        (phases : Definition73AllEdgePhaseConfiguration d N) :
        definition73PhasePairAtSlot (presentation.outgoingPhasePair phases) slot =
          phases (presentation.topEdgeAtSlot slot) := by
      fin_cases slot <;> rfl
    rw [slotRead, slotRead] at phase
    exact phase.trans (congrArg state.1 secondBond)

end

end Boltzmann.Molecule.OrientedTwoAtomCutCarriers
