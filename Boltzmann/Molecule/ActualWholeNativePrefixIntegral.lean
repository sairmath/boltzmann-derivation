module

public import Boltzmann.Molecule.ActualFinitePrefixSuccessor

/-!
# The SAME actual whole source through every finite native polar prefix

One invocation of the actual zero-prefix producer selects all geometric
witnesses before the analytical data. Its retained native incoming-pair
readback supplies every successor. The finite induction therefore adds no
source equality, factorization, matching, or measurability oracle.

The full actual execution is obtained by choosing m equal to its length.
This remains a positive-profile identity. The common contact-profile limit
and canonical singular operator interpretation are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualWholeNativePrefixIntegral

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero ActualFinitePrefixIntegral
open ActualFinitePrefixSuccessor MaskedVectorRemainder
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The literal original whole-source integral equals every actual finite
native prefix, including the whole selected execution and the empty case.
All actual witnesses are chosen ONCE before m, dimension, fixed data,
epsilon, profiles and the SAME original joint Q. -/
theorem exists_actual_whole_source_eq_native_prefix
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : {t : TerminalComponent tree // t ∈ parts},
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : {t : TerminalComponent tree // t ∈ parts}) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : {t : TerminalComponent tree // t ∈ parts}) →
        (terminalData tree i.val).incidence.Atom)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (active : Finset (TerminalComponent tree)) (inside : active ⊆ parts)
      (incoming outgoing : ↥active → RootCoordinate tree)
      (different : ∀ i : ↥active, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i : ↥active, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i : ↥active, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ i : {t : TerminalComponent tree // t ∈ parts},
        (terminalData tree i.val).incidence.atomKind (atom i) = .O) ∧
      (∀ i : {t : TerminalComponent tree // t ∈ parts}, i.val ∈ active ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
      (∀ a : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm a).1 ∉ parts → common a = original a) ∧
      ∀ (m : ℕ) (_hm : m ≤ (selectedExecutionOrder tree active).length)
        (d : ℕ) (_hd : 0 < d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (_he : 0 < epsilon)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        (∫⁻ roots,
          (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity common epsilon (treeConsumedMask tree common) vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
          ∂rootBlockMeasure tree d) =
        finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
          (fun i => atom ⟨i.val, inside i.property⟩)
          (fun i => copy ⟨i.val, inside i.property⟩) common d fixed epsilon vectors radial Q m := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, nativeIncoming, zeroLaw⟩ :=
    exists_actual_source_eq_zero_prefix tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, ?_⟩
  intro m hm d hd fixed epsilon he vectors radial hv hr Q hQ
  let chosenAtom := fun i : ↥active => atom ⟨i.val, inside i.property⟩
  let chosenCopy := fun i : ↥active => copy ⟨i.val, inside i.property⟩
  let integral := fun k : ℕ =>
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      chosenAtom chosenCopy common d fixed epsilon vectors radial Q k
  have step (k : ℕ) (hk : k < (selectedExecutionOrder tree active).length) :
      integral k = integral (k + 1) :=
    finitePrefixIntegral_succ tree active incoming outgoing different ownIncoming ownOutgoing
      chosenAtom chosenCopy common d hd fixed epsilon he vectors radial Q hv hr hQ k hk
      (fun times roots => nativeIncoming ((selectedExecutionOrder tree active)[k]'hk)
        d fixed times roots)
  have chain (k : ℕ) : k ≤ (selectedExecutionOrder tree active).length → integral 0 = integral k := by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        exact (ih (Nat.le_trans (Nat.le_succ k) hk)).trans (step k (Nat.lt_of_succ_le hk))
  exact (zeroLaw d fixed epsilon vectors radial hv hr Q hQ).trans (chain m hm)

end

end Boltzmann.Molecule.ActualWholeNativePrefixIntegral
