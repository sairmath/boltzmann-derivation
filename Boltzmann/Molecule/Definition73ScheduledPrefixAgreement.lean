module

public import Boltzmann.Molecule.Definition73DescendantKernelRecursion
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Definition 7.3: literal scheduled prefix agreement

Locked source: arXiv:2408.07818v3, Definition 7.3 and Remark 7.4,
printed pages 64--66. This module isolates the causal coordinate facts
needed to remove arbitrary unprocessed phase/time seeds from a complete
child-before-parent construction.

The schedule is the existing exact atom linearization, so in particular the
canonical linearization supplied by `ParentAcyclic` can be used directly.
Prefix agreement compares all bottom-end phases, the two actual top-slot
phases of every already visited atom, and those atoms' actual stored times.
The edge partition and strict parent order prove that the next raw local
output fiber reads only agreeing coordinates. Applying the same local
output then establishes successor agreement, not equality of the entire
intermediate states. At the complete prefix, the literal edge partition
and atom enumeration do imply equality of the entire states.

This is an all-edge reader-state result. It neither removes fixed-end
compatibility nor asserts a complete scheduled-kernel seed-independence
theorem, chronological time support, a global associated measure, or
Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Agreement on the actual boundary and already written coordinates of a
scheduled prefix. The remaining phase/time coordinates are unrestricted;
this is a comparison relation, not an assumed causal kernel property. -/
def Definition73PrefixAgreement
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ)
    (first second : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  (∀ bottom : M.BottomEnd, first.1 bottom.1 = second.1 bottom.1) ∧
    (∀ atom : M.Atom, (schedule.indexOf atom).val < count →
      ∀ slot : Fin 2,
        first.1 ((presentations atom).topEdgeAtSlot slot) =
          second.1 ((presentations atom).topEdgeAtSlot slot)) ∧
    (∀ atom : M.Atom, (schedule.indexOf atom).val < count →
      first.2 atom = second.2 atom)

/-- Before any atom is visited, agreement asks for precisely the actual
bottom-end phases, including those on empty particle lines. -/
theorem definition73PrefixAgreement_zero_iff
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Definition73AllEdgeRealAssociatedVariables d M) :
    schedule.Definition73PrefixAgreement presentations 0 first second ↔
      ∀ bottom : M.BottomEnd, first.1 bottom.1 = second.1 bottom.1 := by
  simp [Definition73PrefixAgreement]

/-- Every actual input edge of the next atom is a bottom end or a literal
top slot written strictly earlier. Both alternatives are derived from the
exact edge decomposition and the schedule's actual parent-order law. -/
theorem bottomPort_isBottomEnd_or_topSlot_before
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) {bottomPort : M.Port}
    (hbottom : bottomPort ∈ M.bottomPortsAt (schedule.atomAt index)) :
    M.IsBottomEnd (M.portEdge bottomPort) ∨
      ∃ (child : M.Atom) (slot : Fin 2),
        (schedule.indexOf child).val < index.val ∧
          (presentations child).topEdgeAtSlot slot = M.portEdge bottomPort := by
  rcases RawIncidence.definition73EdgeFromBottomOrTopSlot_surjective
      (M := M) hpath presentations
      (M.portEdge bottomPort) with ⟨address, haddress⟩
  rcases address with bottom | ⟨child, slot⟩
  · change bottom.1 = M.portEdge bottomPort at haddress
    exact Or.inl (haddress ▸ bottom.2)
  · change (presentations child).topEdgeAtSlot slot = M.portEdge bottomPort
      at haddress
    refine Or.inr ⟨child, slot, ?_, haddress⟩
    have hbefore := schedule.indexOf_lt_of_topSlot_eq_bottomPort
      hpath presentations hbottom haddress
    change (schedule.indexOf child).val <
      (schedule.indexOf (schedule.atomAt index)).val at hbefore
    simpa only [indexOf_atomAt] using hbefore

/-- Prefix agreement implies equality of the next atom's ordered literal
incoming phases; no stored time is read by this projection. -/
theorem incomingPhasePair_eq_of_definition73PrefixAgreement
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hagrees : schedule.Definition73PrefixAgreement
      presentations index.val first second) :
    (presentations (schedule.atomAt index)).incomingPhasePair first.1 =
      (presentations (schedule.atomAt index)).incomingPhasePair second.1 := by
  have hread : ∀ bottomPort ∈ M.bottomPortsAt (schedule.atomAt index),
      first.1 (M.portEdge bottomPort) = second.1 (M.portEdge bottomPort) := by
    intro bottomPort hbottom
    rcases schedule.bottomPort_isBottomEnd_or_topSlot_before
        hpath presentations index hbottom with hboundary | ⟨child, slot, hbefore, hshared⟩
    · exact hagrees.1 ⟨M.portEdge bottomPort, hboundary⟩
    · rw [← hshared]
      exact hagrees.2.1 child hbefore slot
  apply Prod.ext
  · exact hread _ (presentations (schedule.atomAt index)).bottomFirst_mem
  · exact hread _ (presentations (schedule.atomAt index)).bottomSecond_mem

/-- The actual raw local output measures agree on two prefix-agreeing
states. Their subsequent whole-state updates need not agree yet, because
the untouched unprocessed coordinates are still carried along. -/
theorem rawAtomPhaseTimeKernel_eq_of_definition73PrefixAgreement
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hagrees : schedule.Definition73PrefixAgreement
      presentations index.val first second) :
    (presentations (schedule.atomAt index)).definition73RawAtomPhaseTimeKernel
        epsilon first =
      (presentations (schedule.atomAt index)).definition73RawAtomPhaseTimeKernel
        epsilon second := by
  have hincoming := schedule.incomingPhasePair_eq_of_definition73PrefixAgreement
    hpath presentations index hagrees
  simp only [Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply,
    hincoming]

/-- Giving both states the same actual local output extends agreement by
one scheduled atom. Bottom ends are not written; previous top slots and
times are preserved; the current two top slots and time are overwritten. -/
theorem definition73PrefixAgreement_update_succ
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hagrees : schedule.Definition73PrefixAgreement
      presentations index.val first second)
    (localOutput : Definition73LocalPhaseTimeOutput d) :
    schedule.Definition73PrefixAgreement presentations (index.val + 1)
      ((presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState
        first localOutput)
      ((presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState
        second localOutput) := by
  have hearlier : ∀ atom : M.Atom, atom ≠ schedule.atomAt index →
      (schedule.indexOf atom).val < index.val + 1 →
        (schedule.indexOf atom).val < index.val := by
    intro atom hne hlt
    have hneval : (schedule.indexOf atom).val ≠ index.val := by
      intro heq
      apply hne
      calc
        atom = schedule.atomAt (schedule.indexOf atom) :=
          (schedule.atomAt_indexOf atom).symm
        _ = schedule.atomAt index := congrArg schedule.atomAt (Fin.ext heq)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro bottom
    have hnot : bottom.1 ∉
        (presentations (schedule.atomAt index)).outgoingEdgeSupport := by
      intro hmem
      simp only [Definition73AtomBranchPresentation.outgoingEdgeSupport,
        Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hfirst | hsecond
      · apply (presentations (schedule.atomAt index)).not_isBottomEnd_topEdgeAtSlot
          hpath 0
        rw [Definition73AtomBranchPresentation.topEdgeAtSlot_zero]
        exact hfirst ▸ bottom.2
      · apply (presentations (schedule.atomAt index)).not_isBottomEnd_topEdgeAtSlot
          hpath 1
        rw [Definition73AtomBranchPresentation.topEdgeAtSlot_one]
        exact hsecond ▸ bottom.2
    rw [(presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
        first localOutput bottom.1 hnot,
      (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
        second localOutput bottom.1 hnot]
    exact hagrees.1 bottom
  · intro atom hlt slot
    by_cases hsame : atom = schedule.atomAt index
    · rw [hsame,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
          hpath first localOutput slot,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
          hpath second localOutput slot]
    · have hnot : (presentations atom).topEdgeAtSlot slot ∉
          (presentations (schedule.atomAt index)).outgoingEdgeSupport := by
        intro hmem
        apply hsame
        exact hpath.eq_atom_of_edgeAtAtomOnSide
          ((presentations atom).topEdgeAtSlot_incidence slot)
          (((presentations (schedule.atomAt index)).mem_outgoingEdgeSupport_iff _).mp hmem)
      rw [(presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
          first localOutput _ hnot,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
          second localOutput _ hnot]
      exact hagrees.2.1 atom (hearlier atom hsame hlt) slot
  · intro atom hlt
    by_cases hsame : atom = schedule.atomAt index
    · rw [hsame,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_time_self,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_time_self]
    · rw [(presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_time_of_ne
          first localOutput hsame,
        (presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_time_of_ne
          second localOutput hsame]
      exact hagrees.2.2 atom (hearlier atom hsame hlt)

/-- Complete-prefix agreement is actual equality of the all-edge phase/time
states: the edge equivalence covers every phase coordinate and the atom
linearization covers every time coordinate. This also handles zero atoms. -/
theorem eq_of_definition73PrefixAgreement_complete
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hagrees : schedule.Definition73PrefixAgreement
      presentations M.atomCount first second) :
    first = second := by
  apply Prod.ext
  · funext edge
    rcases RawIncidence.definition73EdgeFromBottomOrTopSlot_surjective
        (M := M) hpath presentations edge with ⟨address, haddress⟩
    rcases address with bottom | ⟨atom, slot⟩
    · change bottom.1 = edge at haddress
      rw [← haddress]
      exact hagrees.1 bottom
    · change (presentations atom).topEdgeAtSlot slot = edge at haddress
      rw [← haddress]
      exact hagrees.2.1 atom (schedule.indexOf atom).isLt slot
  · funext atom
    exact hagrees.2.2 atom (schedule.indexOf atom).isLt

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
