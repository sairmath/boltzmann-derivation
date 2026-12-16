module

public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Proposition 7.5: the original head presentation at the actual surgery site

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the ordered head branches in (7.14).

This module constructs four literal original-source ports on the actual
two serial strands of the structural deletion site. Site exhaustivity and
line-path uniqueness prove that these ports form a complete Definition 7.3
atom presentation, with no assumed alignment or cardinality surrogate.
The source type retains the original C/O atom kind; the O-retag is used
only to obtain the structural site's unchanged incidence and serial data.

The four edge formulas identify the two lower inputs and two upper outputs
in their actual site order. The resulting state update writes precisely
the output time and ordered output pair into the existing head boundary.
No all-source presentation family, head-kernel factorization, chronological
restriction, physical-indicator identity or global Delta is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

private theorem firstHeadSerial :
    source.incidence.SerialAt input.currentAtom
      input.deletion.site.first.lower input.deletion.site.first.upper := by
  apply (source.incidence.definition75RetagAtomToO_serialAt_iff
    input.currentAtom input.currentAtom _ _).mp
  simpa only [input.retaggedSource_incidence, input.deletion_site_atom] using
    input.deletion.site.first.serial

private theorem secondHeadSerial :
    source.incidence.SerialAt input.currentAtom
      input.deletion.site.second.lower input.deletion.site.second.upper := by
  apply (source.incidence.definition75RetagAtomToO_serialAt_iff
    input.currentAtom input.currentAtom _ _).mp
  simpa only [input.retaggedSource_incidence, input.deletion_site_atom] using
    input.deletion.site.second.serial

/-- Choose the literal port of one proved original-source incidence. -/
private def headPort (side : Side) (edge : source.incidence.Edge)
    (hincidence : source.incidence.EdgeAtAtomOnSide input.currentAtom side edge) :
    {port : source.incidence.Port //
      source.incidence.portAtom port = input.currentAtom ∧
      source.incidence.portSide port = side ∧
      source.incidence.portEdge port = edge} :=
  let hwitness := (source.incidence.edgeAtAtomOnSide_iff
    input.currentAtom side edge).mp hincidence
  ⟨hwitness.choose, hwitness.choose_spec⟩

/-- A complete original-source head presentation aligned to the first and
second actual site strands. The original atom's C/O kind is unchanged. -/
def headPresentation :
    source.incidence.Definition73AtomBranchPresentation input.currentAtom := by
  let firstBottom := input.headPort .bottom input.deletion.site.first.lower
    input.firstHeadSerial.1
  let secondBottom := input.headPort .bottom input.deletion.site.second.lower
    input.secondHeadSerial.1
  let firstTop := input.headPort .top input.deletion.site.first.upper
    input.firstHeadSerial.2.1
  let secondTop := input.headPort .top input.deletion.site.second.upper
    input.secondHeadSerial.2.1
  have hfirstBottom : firstBottom.1 ∈ source.incidence.bottomPortsAt input.currentAtom :=
    (source.incidence.mem_bottomPortsAt input.currentAtom _).mpr
      ⟨firstBottom.2.1, firstBottom.2.2.1⟩
  have hsecondBottom : secondBottom.1 ∈ source.incidence.bottomPortsAt input.currentAtom :=
    (source.incidence.mem_bottomPortsAt input.currentAtom _).mpr
      ⟨secondBottom.2.1, secondBottom.2.2.1⟩
  have hfirstTop : firstTop.1 ∈ source.incidence.topPortsAt input.currentAtom :=
    (source.incidence.mem_topPortsAt input.currentAtom _).mpr
      ⟨firstTop.2.1, firstTop.2.2.1⟩
  have hsecondTop : secondTop.1 ∈ source.incidence.topPortsAt input.currentAtom :=
    (source.incidence.mem_topPortsAt input.currentAtom _).mpr
      ⟨secondTop.2.1, secondTop.2.2.1⟩
  refine
    { bottomFirst := firstBottom.1
      bottomSecond := secondBottom.1
      topFirst := firstTop.1
      topSecond := secondTop.1
      bottomFirst_mem := hfirstBottom
      bottomSecond_mem := hsecondBottom
      topFirst_mem := hfirstTop
      topSecond_mem := hsecondTop
      bottomFirst_ne_second := ?_
      topFirst_ne_second := ?_
      first_serial := ⟨hfirstBottom, hfirstTop, ?_⟩
      second_serial := ⟨hsecondBottom, hsecondTop, ?_⟩
      bottom_exhaustive := ?_
      top_exhaustive := ?_ }
  · intro heq
    exact input.deletion.site.first_lower_ne_second_lower
      (firstBottom.2.2.2.symm.trans
        ((congrArg source.incidence.portEdge heq).trans secondBottom.2.2.2))
  · intro heq
    exact input.deletion.site.first_upper_ne_second_upper
      (firstTop.2.2.2.symm.trans
        ((congrArg source.incidence.portEdge heq).trans secondTop.2.2.2))
  · rw [firstBottom.2.2.2, firstTop.2.2.2]
    exact input.firstHeadSerial.2.2
  · rw [secondBottom.2.2.2, secondTop.2.2.2]
    exact input.secondHeadSerial.2.2
  · intro port hport
    have hmember := (source.incidence.mem_bottomPortsAt input.currentAtom port).mp hport
    have hincidence : input.retaggedSource.incidence.EdgeAtAtomOnSide
        input.deletion.site.atom .bottom (source.incidence.portEdge port) := by
      rw [input.deletion_site_atom]
      apply (input.retaggedSource.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨port, hmember.1, hmember.2, rfl⟩
    rcases (input.deletion.site.bottom_edges _).mp hincidence with hfirst | hsecond
    · exact Or.inl (input.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        (hfirst.trans firstBottom.2.2.2.symm) hmember.2 firstBottom.2.2.1)
    · exact Or.inr (input.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        (hsecond.trans secondBottom.2.2.2.symm) hmember.2 secondBottom.2.2.1)
  · intro port hport
    have hmember := (source.incidence.mem_topPortsAt input.currentAtom port).mp hport
    have hincidence : input.retaggedSource.incidence.EdgeAtAtomOnSide
        input.deletion.site.atom .top (source.incidence.portEdge port) := by
      rw [input.deletion_site_atom]
      apply (input.retaggedSource.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨port, hmember.1, hmember.2, rfl⟩
    rcases (input.deletion.site.top_edges _).mp hincidence with hfirst | hsecond
    · exact Or.inl (input.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        (hfirst.trans firstTop.2.2.2.symm) hmember.2 firstTop.2.2.1)
    · exact Or.inr (input.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        (hsecond.trans secondTop.2.2.2.symm) hmember.2 secondTop.2.2.1)

/-- The first lower input is the literal first site lower edge. -/
@[simp] theorem headPresentation_bottomFirst_edge :
    source.incidence.portEdge input.headPresentation.bottomFirst =
      input.deletion.site.first.lower :=
  (input.headPort .bottom input.deletion.site.first.lower input.firstHeadSerial.1).2.2.2

/-- The second lower input is the literal second site lower edge. -/
@[simp] theorem headPresentation_bottomSecond_edge :
    source.incidence.portEdge input.headPresentation.bottomSecond =
      input.deletion.site.second.lower :=
  (input.headPort .bottom input.deletion.site.second.lower input.secondHeadSerial.1).2.2.2

/-- The first upper output is the literal first site upper edge. -/
@[simp] theorem headPresentation_topFirst_edge :
    source.incidence.portEdge input.headPresentation.topFirst =
      input.deletion.site.first.upper :=
  (input.headPort .top input.deletion.site.first.upper input.firstHeadSerial.2.1).2.2.2

/-- The second upper output is the literal second site upper edge. -/
@[simp] theorem headPresentation_topSecond_edge :
    source.incidence.portEdge input.headPresentation.topSecond =
      input.deletion.site.second.upper :=
  (input.headPort .top input.deletion.site.second.upper input.secondHeadSerial.2.1).2.2.2

/-- Updating the original head writes exactly the output time and the
ordered output pair into the already defined head boundary. -/
theorem headBoundary_headPresentation_updateAllEdgePhaseTimeState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    input.headBoundary
        (input.headPresentation.updateAllEdgePhaseTimeState state output) =
      (output.2, output.1) := by
  apply Prod.ext
  · exact input.headPresentation.updateAllEdgePhaseTimeState_time_self state output
  · apply Prod.ext
    · change input.headPresentation.updateOutgoingAllEdgePhase state.1 output.1
        input.firstUpperIntegrationEdge.1 = output.1.1
      rw [input.firstUpperIntegrationEdge_val, ← input.headPresentation_topFirst_edge]
      exact input.headPresentation.updateOutgoingAllEdgePhase_apply_first
        input.wellFormed.linePathWellFormed state.1 output.1
    · change input.headPresentation.updateOutgoingAllEdgePhase state.1 output.1
        input.secondUpperIntegrationEdge.1 = output.1.2
      rw [input.secondUpperIntegrationEdge_val, ← input.headPresentation_topSecond_edge]
      exact input.headPresentation.updateOutgoingAllEdgePhase_apply_second state.1 output.1

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
