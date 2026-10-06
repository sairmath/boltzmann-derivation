module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomBondFixed
public import Boltzmann.Molecule.Definition812GeneralCutOrderedCoordinates
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates

/-!
# Literal shared fixed tuple for the oriented two-atom cut

Locked paper: arXiv:2408.07818v3, Proposition 9.3(1), printed pages
78--79, and the dependent fixed parameters of Definition 8.12.

The actual fixed output G receives the same two ordered phases: its new
top0 reads the actual free-output F.bottom1, and its inherited top1 reads
the supplied original G.top1. This holds for EVERY free raw state, not
only on a contact source. The original fixed bottom of F is retained in
the supplied original fixed tuple; it is not reclassified as a fixed top.

The proof extends arbitrary free star coordinates through the existing
inverse star partition solely to invoke proved pointwise readers. The
auxiliary complementary star values never enter the statement or define
a source. No source-measure identity, kernel factorization, contact,
all-C, fullness, or absence-of-empty-edges premise is used.

Strict verification and exact source transport are recorded in the source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedSharedFixedTupleReadback

open Classical
open RawIncidence.OvSegment GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOrderedCoordinates
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OrientedTwoAtomBondFixed

noncomputable section

/-- The orientation-neutral anchored tuple agrees with the actual output
reader at every fixed edge. The original parameter carrier is ALL fixed
ends, and in particular may contain original fixed bottoms. -/
theorem anchored_output_fixedPhase_source
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (side : Bool)
    (edge : Definition73FixedEdge
      (generalCutOutputData data wellFormed selection side).incidence) :
    generalCutOutputFixedParameters data wellFormed selection d side
        (generalCutFixedPhaseFromFree data wellFormed selection d
          (definition73RestrictFixedPhase d data.incidence state.1)
          (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
            (definition73RestrictStarPhase d data.incidence state.1)).1) edge =
      (generalCutOutputState data wellFormed selection side
        (generalCutOriginalState wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection state)).1 edge.val := by
  exact generalCutFixedPhaseFromFree_phaseReader data wellFormed selection d state.1
    (generalCutOutputFixedEdge data wellFormed selection side edge)

/-- The literal actual G fixed-top pair is `(F.bottom1, original G.top1)`.
Its first entry is read from the SAME arbitrary free raw state passed to
the actual anchored tuple. No agreement of that state's fixed bottom0
with the supplied original fixed tuple is needed: bottom1 is proved to
belong to the genuine integrated star carrier. Both output fixed-edge
membership proofs come from the actual cut construction. -/
theorem actual_fixed_top_pair_from_free_state
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    {d : ℕ}
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wellFormed {F} false).incidence.Atom) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    let fixedPresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations fixedAtom
    let originalRetained : Definition73FixedEdge data.incidence :=
      ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
    let shared : Definition73FixedEdge
        (generalCutOutputData data wellFormed {F} false).incidence :=
      ⟨fixedPresentation.topEdgeAtSlot 0,
        fixed_output_bond_top_fixed data wellFormed F G different exhaustive presentations
          0 bond bondForm uniqueBond firstBond secondBond fixedAtom⟩
    let retained : Definition73FixedEdge
        (generalCutOutputData data wellFormed {F} false).incidence :=
      ⟨fixedPresentation.topEdgeAtSlot 1,
        fixed_output_inherited_top_fixed data wellFormed F G exhaustive presentations
          1 originalRetained.property fixedAtom⟩
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d
          (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
    (parameters shared, parameters retained) =
      (freeState.1 (freePresentation.bottomEdgeAtSlot 1), originalFixed originalRetained) := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations freeAtom
  let fixedPresentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations fixedAtom
  let originalRetained : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let shared : Definition73FixedEdge
      (generalCutOutputData data wellFormed {F} false).incidence :=
    ⟨fixedPresentation.topEdgeAtSlot 0,
      fixed_output_bond_top_fixed data wellFormed F G different exhaustive presentations
        0 bond bondForm uniqueBond firstBond secondBond fixedAtom⟩
  let retained : Definition73FixedEdge
      (generalCutOutputData data wellFormed {F} false).incidence :=
    ⟨fixedPresentation.topEdgeAtSlot 1,
      fixed_output_inherited_top_fixed data wellFormed F G exhaustive presentations
        1 originalRetained.property fixedAtom⟩
  let freeStar := definition73RestrictStarPhase d
    (generalCutOutputData data wellFormed {F} true).incidence freeState.1
  let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
    (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed freeStar)
  change (parameters shared, parameters retained) =
    (freeState.1 (freePresentation.bottomEdgeAtSlot 1), originalFixed originalRetained)
  let originalStar := (generalCutOutputPhaseMeasurableEquiv data wellFormed {F} d).symm
    (freeStar, fun _ => 0)
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (definition73GlueFixedPhase d data.incidence originalFixed originalStar, fun _ => 0)
  have sourceFixed : definition73RestrictFixedPhase d data.incidence state.1 =
      originalFixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d data.incidence originalFixed originalStar edge
  have sourceStar : definition73RestrictStarPhase d data.incidence state.1 =
      originalStar := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d data.incidence originalFixed originalStar edge
  have split : (generalCutOutputPhaseMeasurableEquiv data wellFormed {F} d
      (definition73RestrictStarPhase d data.incidence state.1)).1 = freeStar := by
    rw [sourceStar]
    exact congrArg Prod.fst
      ((generalCutOutputPhaseMeasurableEquiv data wellFormed {F} d).apply_symm_apply
        (freeStar, fun _ => 0))
  let wholeState := generalCutOriginalState wellFormed.linePathWellFormed
    wellFormed.parentAcyclic {F} state
  let actualFree := generalCutOutputState data wellFormed {F} true wholeState
  let actualFixed := generalCutOutputState data wellFormed {F} false wholeState
  have freeRead : definition73RestrictStarPhase d
      (generalCutOutputData data wellFormed {F} true).incidence actualFree.1 = freeStar :=
    (TerminalCutTopCoordinates.freeStarPhase_actualOutput data wellFormed {F} state).trans split
  have fixedRead (edge : Definition73FixedEdge
      (generalCutOutputData data wellFormed {F} false).incidence) :
      parameters edge = actualFixed.1 edge.val := by
    have read := anchored_output_fixedPhase_source data wellFormed {F} state false edge
    rw [sourceFixed, split] at read
    exact read
  have bottomStar : freePresentation.bottomEdgeAtSlot 1 ∈
      (generalCutOutputData data wellFormed {F} true).incidence.starEdges := by
    by_contra absent
    have fixed := ((generalCutOutputData data wellFormed {F} true).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      _).mp absent
    have same := (free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations 1 fixed_shape freeAtom (freePresentation.bottomEdgeAtSlot 1)).mp fixed
    have slots : (1 : Fin 2) = 0 := freePresentation.bottomEdgeAtSlot_injective
      (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed same
    exact (by decide : (1 : Fin 2) ≠ 0) slots
  have freeSecond : actualFree.1 (freePresentation.bottomEdgeAtSlot 1) =
      freeState.1 (freePresentation.bottomEdgeAtSlot 1) :=
    congrFun freeRead ⟨freePresentation.bottomEdgeAtSlot 1, bottomStar⟩
  have sharedRead := oriented_j2_same_bond_phase data wellFormed F G exhaustive
    presentations 0 bond uniqueBond firstBond secondBond state freeAtom fixedAtom
  have originalAtom :
      (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val
        with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have fixedPairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations false state fixedAtom
  dsimp only at fixedPairs
  rw [originalAtom] at fixedPairs
  have retainedRead := congrArg Prod.snd fixedPairs.2.1
  change actualFixed.1 (fixedPresentation.topEdgeAtSlot 1) =
    state.1 ((presentations G).topEdgeAtSlot 1) at retainedRead
  apply Prod.ext
  · exact (fixedRead shared).trans (sharedRead.2.trans (sharedRead.1.symm.trans freeSecond))
  · exact (fixedRead retained).trans (retainedRead.trans
      (definition73GlueFixedPhase_apply_fixed d data.incidence originalFixed originalStar
        originalRetained))

end

end Boltzmann.Molecule.OrientedSharedFixedTupleReadback
