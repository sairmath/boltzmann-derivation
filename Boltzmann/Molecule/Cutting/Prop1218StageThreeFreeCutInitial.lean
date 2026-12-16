module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutDegree
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectSource
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# Initial native DOWN data for the actual free-cut SELECT parts

The actual cut preserves the fixed-end predicate on its selected ports.
Combining this with the actual current-remainder comparison gives the
initial degree of the second free cut. The same original canonical SELECT
source then supplies no C-bottom fixed end and degree three or four on
each selected part, without an output or execution certificate.

Both actual cuts retain all original atoms. The initial carrier is the
selected part A, not univ. Later deletions, shape and execution transport,
and Four counting are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.OriginalPortBridge
open OvSegment.OriginalCutIncidence OvSegment.OriginalCutArity
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutStarData
open Definition812OrderedCut

variable {M : RawIncidence}

private theorem selectedCut_affected_port_not_fixed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (port : OriginalBondPort segment) (hp : M.portAtom port.val ∈ selection) :
    originalBondCutEdgeForm hpath hacyclic segment hmax nonemptyAtoms selection selected
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms
        selection selected port) ≠ .nonemptyEnd .fixed := by
  classical
  let indices := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let hasSelected :=
    originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected
  intro fixedForm
  cases shape : originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms
      selection selected port with
  | inl output =>
      exact orderedOutput_not_fixed indices hasSelected output
        (by simpa only [shape, originalBondCutEdgeForm] using fixedForm)
  | inr fixed =>
      have portEq := (originalBondCutPortEdge_eq_fixed_iff hpath hacyclic segment hmax
        nonemptyAtoms selection selected fixed port).mp shape
      have fixedOwner : (Incidence.fixedCopyPort indices hasSelected fixed).val.1 =
          fixed.val := (EdgeFormData.fixedCopy_orientation indices hasSelected fixed).2.2.1
      have owner : M.portAtom port.val =
          (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms fixed.val).val := by
        rw [portEq, orderedOriginalBondPortEquiv_atom hpath hacyclic segment hmax nonemptyAtoms]
        rw [fixedOwner]
      apply fixed.property
      apply (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms
        selection fixed.val).mpr
      rw [← owner]
      exact hp

/-- Cutting a carrier as free preserves the fixed-end predicate at every
selected original port, for both C- and O-atoms and without regularity or
valence assumptions. The left side is the actual constructed incidence. -/
theorem p1218_selectedCut_fixed_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.portForm A p = .nonemptyEnd .fixed ↔
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  have actualForm : N.portForm A p = N.edgeForm (N.portEdge p) :=
    p1218_selectedCut_portForm hpath hacyclic A hp
  change N.portForm A p = _ ↔ _
  rw [actualForm]
  by_cases affected : OriginalPortAffected hpath A p
  · let edgeClass : AffectedOriginalClass hpath A :=
      ⟨M.maximalOvSegmentOf (M.portEdge p), affected.2⟩
    let localPort := affectedPortInCanonicalSegment hpath A p affected
    have localNotFixed := selectedCut_affected_port_not_fixed hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (affectedClass_atoms_nonempty hpath A edgeClass)
      A (affectedClass_selected_nonempty hpath A edgeClass) localPort hp
    have newNotFixed : N.edgeForm (N.portEdge p) ≠ .nonemptyEnd .fixed := by
      change (generalCutRaw hpath hacyclic A).edgeForm
        ((generalCutRaw hpath hacyclic A).portEdge localPort.val) ≠ _
      rw [generalCutRaw_portEdge_affected hpath hacyclic A ⟨edgeClass, localPort⟩,
        generalCutRaw_edgeForm_named]
      exact localNotFixed
    constructor
    · intro fixedForm
      exact False.elim (newNotFixed fixedForm)
    · intro fixedForm
      rw [affected.1] at fixedForm
      cases fixedForm
  · change (generalCutRaw hpath hacyclic A).edgeForm
      ((generalCutRaw hpath hacyclic A).portEdge p) = _ ↔ _
    rw [generalCutRaw_portEdge_untouched hpath hacyclic A p affected,
      generalCutRaw_untouched_edgeForm]

/-- The second actual free cut has the original current degree on its
selected atoms, hence the degree of the existing legacy free piece. -/
theorem p1218_currentFreeCut_degree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) (inside : A ⊆ S) {a : M.Atom} (ha : a ∈ A) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    N1.degreeIn A a = M.degreeIn S a ∧
      N1.degreeIn A a = M.pieceDegree S A a := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path := generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic := generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path acyclic A
  have same : (N1.nonFixedPortsIn A a : Finset M.Port) = N0.nonFixedPortsIn S a := by
    apply Finset.ext
    intro p
    refine (N1.mem_nonFixedPortsIn A a p).trans ?_
    refine Iff.trans ?_ (N0.mem_nonFixedPortsIn S a p).symm
    change (M.portAtom p = a ∧ N1.portForm A p ≠ .nonemptyEnd .fixed) ↔
      (M.portAtom p = a ∧ N0.portForm S p ≠ .nonemptyEnd .fixed)
    refine and_congr_right fun owner => ?_
    have selected : M.portAtom p ∈ A := owner ▸ ha
    have currentForm : N0.portForm S p = N0.edgeForm (N0.portEdge p) :=
      N0.portForm_of_intact
        (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S (inside selected))
    have fixed := p1218_selectedCut_fixed_iff path acyclic A selected
    have currentFixed : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed ↔
        N0.portForm S p = .nonemptyEnd .fixed := by rw [currentForm]
    exact not_congr (fixed.trans currentFixed)
  have degree : N1.degreeIn A a = N0.degreeIn S a := congrArg Finset.card same
  have original : N1.degreeIn A a = M.degreeIn S a :=
    degree.trans (p1218_currentCut_degree hpath hacyclic hreg S (inside ha))
  exact ⟨original, original.trans (M.pieceDegree_eq_degreeIn hpath hreg ha).symm⟩

/-- Each part of the same actual SELECT output is an admissible native
DOWN input after the actual complement cut followed by its free cut.
The original canonical lower carrier supplies its no-bottom condition
and its degree-three-or-four regime; no new selection is performed. -/
theorem p1218_selectPart_native_initial
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {A : Finset M.Atom} (part : A ∈ G) :
    let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
    let path0 : N0.LinePathWellFormed :=
      generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
    let acyclic0 : N0.ParentAcyclic :=
      generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
    let N1 := generalCutIncidence path0 acyclic0 A
    N1.NoCBottomFixedEndIn A A ∧
      ∀ a ∈ A, N1.degreeIn A a = 3 ∨ N1.degreeIn A a = 4 := by
  classical
  let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  change N1.NoCBottomFixedEndIn A A ∧
    ∀ a ∈ A, N1.degreeIn A a = 3 ∨ N1.degreeIn A a = 4
  obtain ⟨_, _, _, _, _, _, _, _, inside, _, _, _⟩ := output
  have unionLower : G.biUnion id ⊆ U.lower :=
    inside.trans (p1218_componentHull_subset U.state U.lower
      (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
  have partLower : A ⊆ U.lower := by
    intro a ha
    exact unionLower (Finset.mem_biUnion.mpr ⟨A, part, ha⟩)
  have partState : A ⊆ U.state :=
    partLower.trans (proposition1217_lower_subset_state U)
  constructor
  · intro p hp kind side fixed
    change M.portAtom p ∈ A at hp
    change M.atomKind (M.portAtom p) = .C at kind
    change M.portSide p = .bottom at side
    have inherited : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed :=
      (p1218_selectedCut_fixed_iff path0 acyclic0 A hp).mp fixed
    have currentFixed : N0.portForm U.state p = .nonemptyEnd .fixed := by
      rw [N0.portForm_of_intact
        (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic U.state
          (partState hp))]
      exact inherited
    have originalFixed : M.portForm U.state p = .nonemptyEnd .fixed :=
      (p1218_currentCut_cPort_fixed_iff hpath hacyclic U.state
        (partState hp) kind).mp currentFixed
    exact canonical.2.2 p (partLower hp) kind side originalFixed
  · intro a ha
    have same : N1.degreeIn A a = M.degreeIn U.state a :=
      (p1218_currentFreeCut_degree hpath hacyclic hreg U.state A partState ha).1
    have lowerBound := proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom canonical (partLower ha)
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state a
    rw [same]
    omega

end Boltzmann.Molecule.RawIncidence
