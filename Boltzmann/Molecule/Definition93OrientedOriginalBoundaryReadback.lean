module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition93OrientedOriginalFixedPairVolume

/-!
# Original fixed-boundary readback through the actual free output

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

For EVERY original raw state, the canonical actual free atom's first
bottom coordinate is the literal original F.bottom0. The existing unique
bond geometry proves the needed phase-pair preservation; there is no
contact, support, source or almost-everywhere premise.

Together with the unchanged original G top reader, this is exactly the
existing ordered chart of the original ALL-fixed boundary. It provides
pointwise transport for joint original boundary tests. It does not assert
that arbitrary output states lie in the original-state image, identify a
mixed-fixed source fiber, or remove any singular-measure premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalBoundaryReadback

open Classical
open OrientedTwoAtomCutCarriers OrientedOriginalFixedPairVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

/-- The canonical actual free atom reads the SAME original first bottom
phase, pointwise on all original states including fixed and empty edges. -/
theorem actual_free_bottom_zero_original
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    let freeState := generalCutOutputState data wellFormed {F} true
      (generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic {F} state)
    freeState.1 (freePresentation.bottomEdgeAtSlot 0) =
      state.1 ((presentations F).bottomEdgeAtSlot 0) := by
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  have decoded : (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
    congrArg Subtype.val
      ((generalCutOutputAtomEquiv data wellFormed {F} true).apply_symm_apply ⟨F, by simp⟩)
  have pairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations true state freeAtom
  have phase := congrArg Prod.fst pairs.1
  change _ = state.1 ((presentations
    (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val).bottomEdgeAtSlot 0)
    at phase
  rw [decoded] at phase
  exact phase

/-- The actual free first-bottom reader and the original retained top
reader form precisely the existing native original fixed-boundary chart.
The state is an ORIGINAL raw state, not an arbitrary output-pair tuple. -/
theorem actual_free_original_boundary_eq_fixedPairChart
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    let freeState := generalCutOutputState data wellFormed {F} true
      (generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic {F} state)
    (freeState.1 (freePresentation.bottomEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot other)) =
      fixedPairChart data wellFormed F G presentations other fixed_shape d
        (definition73RestrictFixedPhase d data.incidence state.1) := by
  dsimp only
  rw [fixedPairChart_restrict]
  exact Prod.ext
    (actual_free_bottom_zero_original data wellFormed F presentations bond uniqueBond state) rfl

end

end Boltzmann.Molecule.OrientedOriginalBoundaryReadback
