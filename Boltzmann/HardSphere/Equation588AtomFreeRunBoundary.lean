module

public import Boltzmann.HardSphere.Equation588MatchedEndReplacementBoundary

/-!
# Atom-free matched-end and finite-run boundary for equation (5.88)

This module records the exact incidence consequence of the paper's
empty-particle-line convention.  It does not add nonemptiness to Definition
5.7 or to the equation-(5.87) sequence.  It proves that bond eligibility at
one adjacent interface is equivalent to both literal source lines carrying
atoms, and that every occurrence in a nontrivial coherent atom-free run is
ineligible for the naive one-bond-per-interface replacement.  The explicit
tagged-source equality in a run step is the required bridge between the two
dependent piece carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- An exact oriented line path is the empty one-edge alternative exactly
when the line carries no atom. -/
theorem equation588_formsEmptyParticleLinePath_iff_atomFree
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (line : incidence.Line) :
    (incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd ∧
        incidence.edgesOfLine line =
          {(hpath.lineEnds.bottomEndOf line).1}) ↔
      ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line := by
  constructor
  · intro hempty
    rintro ⟨atom, port, hportAtom, hportLine⟩
    have hmem : incidence.portEdge port ∈ incidence.edgesOfLine line :=
      (incidence.mem_edgesOfLine line _).mpr hportLine
    rw [hempty.2, Finset.mem_singleton] at hmem
    have hportMem : port ∈ incidence.portsOfEdge
        (hpath.lineEnds.bottomEndOf line).1 := by
      simp only [RawIncidence.portsOfEdge, Finset.mem_filter]
      exact ⟨incidence.mem_portFinset port, hmem⟩
    rw [incidence.portsOfEdge_eq_empty_of_emptyEnd
      hpath.emptyEndArity hempty.1] at hportMem
    simp at hportMem
  · intro hfree
    have hbottom : incidence.edgeForm
        (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd := by
      by_contra hnotEmpty
      obtain ⟨_htop, startAtom, walk, _hedges, _hatoms, _hfiber⟩ :=
        hpath.exists_traversal_of_bottom_not_emptyEnd line hnotEmpty
      apply hfree
      refine ⟨startAtom, ?_⟩
      cases walk with
      | finish serial =>
          rcases serial.1 with ⟨port, hport⟩
          rw [incidence.mem_portsAtAtomOnSide] at hport
          exact ⟨port, hport.1.1, by
            rw [hport.2, hpath.lineEnds.lineOfEdge_bottomEndOf]⟩
      | step serial parentVia rest =>
          rcases serial.1 with ⟨port, hport⟩
          rw [incidence.mem_portsAtAtomOnSide] at hport
          exact ⟨port, hport.1.1, by
            rw [hport.2, hpath.lineEnds.lineOfEdge_bottomEndOf]⟩
    exact ⟨hbottom,
      hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hbottom⟩

/-- A certified line carries an atom exactly when its bottom end is
nonempty. -/
theorem equation588_bottomEnd_not_empty_iff_atomBearing
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (line : incidence.Line) :
    incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd ↔
      ∃ atom : incidence.Atom, incidence.AtomOnLine atom line := by
  classical
  have hempty := equation588_formsEmptyParticleLinePath_iff_atomFree
    incidence hpath line
  constructor
  · intro hnotEmpty
    by_contra hfree
    exact hnotEmpty ((hempty.mpr hfree).1)
  · rintro ⟨atom, hatom⟩ hbottom
    exact (hempty.mp ⟨hbottom,
      hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hbottom⟩)
        ⟨atom, hatom⟩

/-- The same exact atom-bearing boundary holds at the top end. -/
theorem equation588_topEnd_not_empty_iff_atomBearing
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (line : incidence.Line) :
    incidence.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd ↔
      ∃ atom : incidence.Atom, incidence.AtomOnLine atom line := by
  constructor
  · intro htop
    apply (equation588_bottomEnd_not_empty_iff_atomBearing
      incidence hpath line).mp
    intro hbottom
    have hedge := hpath.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd line hbottom
    apply htop
    rw [hedge]
    exact hbottom
  · intro hatom htop
    have hedge := hpath.lineEnds.topEndOf_eq_bottomEndOf_of_emptyEnd line htop
    have hbottom : incidence.edgeForm
        (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd := by
      rw [← hedge]
      exact htop
    exact ((equation588_bottomEnd_not_empty_iff_atomBearing
      incidence hpath line).mpr hatom) hbottom

/-- The top-end presentation gives the same exact one-edge empty-path
alternative as the bottom-end presentation. -/
theorem equation588_formsEmptyParticleLinePathAtTop_iff_atomFree
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (line : incidence.Line) :
    (incidence.edgeForm (hpath.lineEnds.topEndOf line).1 = .emptyEnd ∧
        incidence.edgesOfLine line =
          {(hpath.lineEnds.topEndOf line).1}) ↔
      ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line := by
  constructor
  · intro htop
    have hedge := hpath.lineEnds.topEndOf_eq_bottomEndOf_of_emptyEnd
      line htop.1
    apply (equation588_formsEmptyParticleLinePath_iff_atomFree
      incidence hpath line).mp
    constructor
    · rw [← hedge]
      exact htop.1
    · rw [← hedge]
      exact htop.2
  · intro hfree
    have hbottom := (equation588_formsEmptyParticleLinePath_iff_atomFree
      incidence hpath line).mpr hfree
    have hedge := hpath.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd
      line hbottom.1
    constructor
    · rw [hedge]
      exact hbottom.1
    · rw [hedge]
      exact hbottom.2

/-- A chosen bottom end is nonempty exactly when its owning line carries an
atom. -/
theorem equation588_bottomEnd_not_empty_iff_owner_atomBearing
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (endEdge : incidence.BottomEnd) :
    incidence.edgeForm endEdge.1 ≠ .emptyEnd ↔
      ∃ atom : incidence.Atom,
        incidence.AtomOnLine atom (incidence.lineOfEdge endEdge.1) := by
  simpa only [hpath.lineEnds.bottomEndOf_lineOfEdge] using
    (equation588_bottomEnd_not_empty_iff_atomBearing incidence hpath
      (incidence.lineOfEdge endEdge.1))

/-- A chosen top end is nonempty exactly when its owning line carries an
atom. -/
theorem equation588_topEnd_not_empty_iff_owner_atomBearing
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (endEdge : incidence.TopEnd) :
    incidence.edgeForm endEdge.1 ≠ .emptyEnd ↔
      ∃ atom : incidence.Atom,
        incidence.AtomOnLine atom (incidence.lineOfEdge endEdge.1) := by
  simpa only [hpath.lineEnds.topEndOf_lineOfEdge] using
    (equation588_topEnd_not_empty_iff_atomBearing incidence hpath
      (incidence.lineOfEdge endEdge.1))

/-- A chosen bottom end presents an exact one-edge empty particle line
exactly when its owning line carries no atom. -/
theorem equation588_formsEmptyParticleLinePathAtBottomEnd_iff_atomFree
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (endEdge : incidence.BottomEnd) :
    (incidence.edgeForm endEdge.1 = .emptyEnd ∧
        incidence.edgesOfLine (incidence.lineOfEdge endEdge.1) =
          {endEdge.1}) ↔
      ¬ ∃ atom : incidence.Atom,
        incidence.AtomOnLine atom (incidence.lineOfEdge endEdge.1) := by
  simpa only [hpath.lineEnds.bottomEndOf_lineOfEdge] using
    (equation588_formsEmptyParticleLinePath_iff_atomFree incidence hpath
      (incidence.lineOfEdge endEdge.1))

/-- A chosen top end presents an exact one-edge empty particle line exactly
when its owning line carries no atom. -/
theorem equation588_formsEmptyParticleLinePathAtTopEnd_iff_atomFree
    (incidence : RawIncidence) (hpath : incidence.LinePathWellFormed)
    (endEdge : incidence.TopEnd) :
    (incidence.edgeForm endEdge.1 = .emptyEnd ∧
        incidence.edgesOfLine (incidence.lineOfEdge endEdge.1) =
          {endEdge.1}) ↔
      ¬ ∃ atom : incidence.Atom,
        incidence.AtomOnLine atom (incidence.lineOfEdge endEdge.1) := by
  simpa only [hpath.lineEnds.topEndOf_lineOfEdge] using
    (equation588_formsEmptyParticleLinePathAtTop_iff_atomFree incidence hpath
      (incidence.lineOfEdge endEdge.1))

/-! ## Adjacent equation-(5.88) interfaces -/

/-- The literal raw line owning the lower piece's matched top end. -/
def equation588InterfaceLeftOwnerLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces interface.1.1).1.data.incidence.Line :=
  (sequence.pieces interface.1.1).1.data.incidence.lineOfEdge
    (equation588InterfaceLeftTopEnd sequence interface).1.1

/-- The literal raw line owning the upper piece's matched bottom end. -/
def equation588InterfaceRightOwnerLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.Line :=
  (sequence.pieces
    (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.lineOfEdge
      (equation588InterfaceRightBottomEnd sequence interface).1.1

/-- The left endpoint owner is literally the selected root line. -/
theorem equation588InterfaceLeftOwnerLine_eq_rootLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588InterfaceLeftOwnerLine sequence interface =
      interface.2.1 := by
  unfold equation588InterfaceLeftOwnerLine
  change (sequence.pieces interface.1.1).1.data.incidence.lineOfEdge
      (((sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed
        |>.topEndOf interface.2.1).1) = interface.2.1
  exact (sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed
    |>.lineOfEdge_topEndOf interface.2.1

/-- The right endpoint owner is literally the line selected by the adjacent
label-preserving interface equivalence. -/
theorem equation588InterfaceRightOwnerLine_eq_interfaceLineEquiv
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588InterfaceRightOwnerLine sequence interface =
      (sequence.interfaceLineEquiv interface.1.1
        (equation588AdjacentInterfaceNext interface.1)
        (equation588AdjacentInterface_succ_next interface.1)
        interface.2).1 := by
  unfold equation588InterfaceRightOwnerLine
  change (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.lineOfEdge
        ((sequence.interfaceEndEquiv interface.1.1
          (equation588AdjacentInterfaceNext interface.1)
          (equation588AdjacentInterface_succ_next interface.1)
          (equation588InterfaceLeftTopEnd sequence interface)).1) = _
  unfold Equation587ExactRegularRepresentativeSequence.interfaceEndEquiv
  rw [adjacentInterfaceEndEquiv_owner]
  unfold Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv
  congr 2
  exact (rootLineEquivRootTopEnd
    (sequence.pieces interface.1.1).1).symm_apply_apply interface.2

/-- The lower matched top end is nonempty exactly under the pointwise
atom-bearing condition on its literal source piece line. -/
theorem equation588Interface_left_not_empty_iff_atomBearing
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces interface.1.1).1.data.incidence.edgeForm
        (equation588InterfaceLeftTopEnd sequence interface).1.1 ≠
      .emptyEnd ↔
      ∃ atom : (sequence.pieces interface.1.1).1.data.incidence.Atom,
        (sequence.pieces interface.1.1).1.data.incidence.AtomOnLine atom
          (equation588InterfaceLeftOwnerLine sequence interface) := by
  exact equation588_topEnd_not_empty_iff_owner_atomBearing
    (sequence.pieces interface.1.1).1.data.incidence
    (sequence.pieces interface.1.1).1.wellFormed.linePathWellFormed
    (equation588InterfaceLeftTopEnd sequence interface).1

/-- The upper matched bottom end is nonempty exactly under the pointwise
atom-bearing condition on its literal source piece line. -/
theorem equation588Interface_right_not_empty_iff_atomBearing
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.edgeForm
        (equation588InterfaceRightBottomEnd sequence interface).1.1 ≠
      .emptyEnd ↔
      ∃ atom : (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.Atom,
        (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.AtomOnLine
            atom
            (equation588InterfaceRightOwnerLine sequence interface) := by
  exact equation588_bottomEnd_not_empty_iff_owner_atomBearing
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.wellFormed.linePathWellFormed
    (equation588InterfaceRightBottomEnd sequence interface).1

/-- Exact eligibility criterion: an adjacent occurrence supplies two source
ports if and only if both literal source piece lines carry atoms. -/
theorem equation588Interface_endpointsNonempty_iff_atomBearing
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    Equation588InterfaceEndpointsNonempty sequence interface ↔
      (∃ atom : (sequence.pieces interface.1.1).1.data.incidence.Atom,
        (sequence.pieces interface.1.1).1.data.incidence.AtomOnLine atom
          (equation588InterfaceLeftOwnerLine sequence interface)) ∧
      ∃ atom : (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.Atom,
        (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.AtomOnLine
            atom
            (equation588InterfaceRightOwnerLine sequence interface) := by
  exact and_congr
    (equation588Interface_left_not_empty_iff_atomBearing
      sequence interface)
    (equation588Interface_right_not_empty_iff_atomBearing
      sequence interface)

/-- A source-facing obstruction at one interface: atom-freeness of either
matched piece line rules out the naive two-source-port bond candidate. -/
theorem equation588Interface_not_endpointsNonempty_of_atomFree
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence)
    (hfree :
      (¬ ∃ atom : (sequence.pieces interface.1.1).1.data.incidence.Atom,
        (sequence.pieces interface.1.1).1.data.incidence.AtomOnLine atom
          (equation588InterfaceLeftOwnerLine sequence interface)) ∨
      ¬ ∃ atom : (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.Atom,
        (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.AtomOnLine
            atom
            (equation588InterfaceRightOwnerLine sequence interface)) :
    ¬ Equation588InterfaceEndpointsNonempty sequence interface := by
  rw [equation588Interface_endpointsNonempty_iff_atomBearing]
  exact not_and_or.mpr hfree

/-! ## Exact finite empty-run boundary -/

/-- One coherent atom-free middle step of an interface run.  The tagged-edge
equality is an explicit compatibility bridge between two dependent Sigma
source carriers; atom-freeness alone cannot identify source pieces or edges.
-/
def Equation588AtomFreeRunStep
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (incoming outgoing : Equation588InterfaceOccurrence sequence) : Prop :=
  equation588MatchedEndRoleSource sequence
      ⟨incoming, .rightBottom⟩ =
    equation588MatchedEndRoleSource sequence
      ⟨outgoing, .leftTop⟩ ∧
    ¬ ∃ atom : (sequence.pieces
        (equation588AdjacentInterfaceNext incoming.1)).1.data.incidence.Atom,
      (sequence.pieces
        (equation588AdjacentInterfaceNext incoming.1)).1.data.incidence.AtomOnLine
          atom
          (equation588InterfaceRightOwnerLine sequence incoming)

/-- Every coherent atom-free middle step obstructs both adjacent naive bond
candidates. -/
theorem equation588AtomFreeRunStep_obstructs_both
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (incoming outgoing : Equation588InterfaceOccurrence sequence)
    (hstep : Equation588AtomFreeRunStep
      sequence incoming outgoing) :
    ¬ Equation588InterfaceEndpointsNonempty sequence incoming ∧
      ¬ Equation588InterfaceEndpointsNonempty sequence outgoing := by
  have hempty : (sequence.pieces
      (equation588AdjacentInterfaceNext incoming.1)).1.data.incidence.edgeForm
        (equation588InterfaceRightBottomEnd sequence incoming).1.1 =
      .emptyEnd := by
    by_contra hnotEmpty
    exact hstep.2
      ((equation588Interface_right_not_empty_iff_atomBearing
        sequence incoming).mp hnotEmpty)
  exact equation588_sharedEmptyMiddle_obstructs_candidateSlots
    sequence incoming outgoing hstep.1 hempty

/-- A finite run of interface occurrences with an atom-free coherent middle
line at every adjacent step. -/
def Equation588AtomFreeInterfaceRun
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (n : ℕ)
    (run : Fin (n + 1) → Equation588InterfaceOccurrence sequence) : Prop :=
  ∀ i : Fin n,
    Equation588AtomFreeRunStep sequence
      (run i.castSucc) (run i.succ)

/-- Pointwise boundary for a whole finite empty run: every adjacent pair of
occurrences is simultaneously ineligible. -/
theorem equation588AtomFreeInterfaceRun_stepwise_obstruction
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (n : ℕ)
    (run : Fin (n + 1) → Equation588InterfaceOccurrence sequence)
    (hrun : Equation588AtomFreeInterfaceRun sequence n run) :
    ∀ i : Fin n,
      ¬ Equation588InterfaceEndpointsNonempty sequence (run i.castSucc) ∧
        ¬ Equation588InterfaceEndpointsNonempty sequence (run i.succ) := by
  intro i
  exact equation588AtomFreeRunStep_obstructs_both
    sequence (run i.castSucc) (run i.succ) (hrun i)

/-- If a finite empty run has at least one middle step, every occurrence in
the run is ineligible for the naive one-bond-per-interface construction. -/
theorem equation588AtomFreeInterfaceRun_all_ineligible
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (n : ℕ) (hn : 0 < n)
    (run : Fin (n + 1) → Equation588InterfaceOccurrence sequence)
    (hrun : Equation588AtomFreeInterfaceRun sequence n run) :
    ∀ j : Fin (n + 1),
      ¬ Equation588InterfaceEndpointsNonempty sequence (run j) := by
  intro j
  by_cases hj : j.1 < n
  · let i : Fin n := ⟨j.1, hj⟩
    have hij : i.castSucc = j := by
      apply Fin.ext
      rfl
    rw [← hij]
    exact (equation588AtomFreeInterfaceRun_stepwise_obstruction
      sequence n run hrun i).1
  · have hjval : j.1 = n := by
      have hjle : j.1 ≤ n := by omega
      omega
    let i : Fin n := ⟨n - 1, by omega⟩
    have hij : i.succ = j := by
      apply Fin.ext
      simp only [Fin.succ_mk, i]
      omega
    rw [← hij]
    exact (equation588AtomFreeInterfaceRun_stepwise_obstruction
      sequence n run hrun i).2

end

end Boltzmann.HardSphere
