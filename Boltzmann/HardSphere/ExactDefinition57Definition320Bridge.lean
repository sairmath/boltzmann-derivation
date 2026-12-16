module

public import Boltzmann.HardSphere.PenroseClasses
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact bridge from Definition 5.7 to Definition 3.20

Definition 5.7 states that its one-root set `F_Lambda` is the set
`T_{Lambda_ell}` introduced in Definition 3.20.  The two formalizations use
different, extensionally correct carriers:

* Definition 5.7 uses the global edge quotients `DeletedCluster` and
  `MoleculeComponent`;
* the corrected Definition 3.20 uses quotients of the particle lines
  occurring in the unique layer.

They are therefore not definitionally equal.  This module constructs the
canonical one-layer line, cluster, and component equivalences and proves
that they preserve cluster particle and recollision numbers, component
cluster numbers, and the auxiliary cluster forest.  It also proves that
Definition 5.7's component-root condition is equivalent to the complete
linewise clause in Definition 3.20(1b).

There is one genuine difference between the two literal predicates.
Definition 3.20 explicitly requires no initial links, while Definition 5.7
does not repeat that condition.  Representative compatibility consequently
requires `noInitialLinks` explicitly; it is not silently inferred from the
Definition-5.7 predicate.  The bottom initial-link forest then follows
formally.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Root labels and the redundant particle cap -/

/-- For injectively labeled molecule lines, the literal root-label set
`[1]` is equivalent to having a unique root line labeled by `1`. -/
theorem definition57RootLabelsAreInitialSegment_one_iff
    (M : LabeledMolecule) :
    Definition57RootLabelsAreInitialSegment 1 M ↔
      MoleculeData.HasUniqueRootLabeledOne M := by
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by
    ext label
    simp
  rw [Definition57RootLabelsAreInitialSegment, hIcc]
  constructor
  · intro hlabels
    have honeMem : 1 ∈ M.labels.rootLabelSet M.data.layers := by
      rw [hlabels]
      simp
    rcases (M.labels.mem_rootLabelSet M.data.layers 1).mp honeMem with
      ⟨root, hroot, hrootLabel⟩
    constructor
    · refine ⟨root, hroot, ?_⟩
      intro line hline
      have hlineMem : M.labels line ∈
          M.labels.rootLabelSet M.data.layers :=
        (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mpr
          ⟨line, hline, rfl⟩
      rw [hlabels] at hlineMem
      have hlineLabel : M.labels line = 1 := by simpa using hlineMem
      exact M.labels.injective (hlineLabel.trans hrootLabel.symm)
    · intro line hline
      have hlineMem : M.labels line ∈
          M.labels.rootLabelSet M.data.layers :=
        (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mpr
          ⟨line, hline, rfl⟩
      rw [hlabels] at hlineMem
      simpa using hlineMem
  · intro hroot
    ext label
    simp only [Finset.mem_singleton]
    constructor
    · intro hlabel
      rcases (M.labels.mem_rootLabelSet M.data.layers label).mp hlabel with
        ⟨line, hline, rfl⟩
      exact hroot.2 line hline
    · intro hlabel
      rcases hroot.1 with ⟨root, hrootLine, _hunique⟩
      apply (M.labels.mem_rootLabelSet M.data.layers label).mpr
      exact ⟨root, hrootLine, (hroot.2 root hrootLine).trans hlabel.symm⟩

/-- The positive particle cap in Definition 3.20 is automatic in the
one-root case. -/
theorem definition57320_oneRoot_crossingCard_le
    (M : LabeledMolecule)
    (earlier : MoleculeData.Definition320TParameters)
    (hroot : MoleculeData.HasUniqueRootLabeledOne M) :
    (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card ≤
      earlier.particleCap :=
  hroot.topLayerCrossingCard_le_particleCap earlier

/-! ## Initial-link mismatch -/

/-- A zero initial-link carrier has an edgeless bottom-link multigraph and
therefore satisfies Definition 3.20's bottom forest clause. -/
theorem bottomInitialLinkGraphIsForest_of_linkCount_eq_zero
    (M : LabeledMolecule)
    (hzero : M.data.incidence.linkCount = 0) :
    M.data.BottomInitialLinkGraphIsForest M.wellFormed := by
  have hlinkFinset : M.data.incidence.linkFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa only [M.data.incidence.card_linkFinset] using hzero
  let graph := M.data.bottomInitialLinkMultigraph M.wellFormed
  letI : IsEmpty (M.data.BottomInitialLinkEdge M.wellFormed) :=
    ⟨fun edge => by
      have hmem : edge.1 ∈ M.data.incidence.linkFinset := by simp
      rw [hlinkFinset] at hmem
      simp at hmem⟩
  change graph.IsForest
  apply graph.isForest_of_rankedCertificate
  exact {
    rank := fun _ => 0
    edgeParent := fun edge => isEmptyElim edge
    edgeChild := fun edge => isEmptyElim edge
    connects := fun edge => isEmptyElim edge
    rank_decreases := fun edge => isEmptyElim edge
    edgeChild_injective := fun edge => isEmptyElim edge
  }

/-! ## Explicit carrier and clause transport -/

/-- Numerical agreement between the fixed Definition-5.7 caps and the
corresponding Definition-3.20 `T` parameters.  The ambient upper layer `L`
and positive particle cap occur only in the earlier definition. -/
structure Definition57320ExactTParameterAgreement
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters) : Prop where
  layer_eq : earlier.ell = ell
  clusterCap_eq : earlier.clusterCap = parameters.Lambda
  recollisionCap_eq : earlier.recollisionCap = parameters.Gamma

/-! ### Canonical carrier equivalences in one physical layer -/

/-- Every atom belongs to the unique physical layer. -/
theorem definition57320_atomLayer_eq_top
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (atom : M.data.incidence.Atom) :
    M.data.layers.atomLayer atom = M.data.layers.bounds.top := by
  apply Subtype.ext
  have hlower := AtomLayer.lower_le (M.data.layers.atomLayer atom)
  have hupper := AtomLayer.le_upper (M.data.layers.atomLayer atom)
  have hbounds : M.data.layers.bounds.ellLo =
      M.data.layers.bounds.ellHi :=
    hsingle.1.trans hsingle.2.symm
  change (M.data.layers.atomLayer atom).1 =
    M.data.layers.bounds.ellHi
  omega

/-- Every particle line occurs in the unique physical layer, including an
atom-free line. -/
theorem definition57320_line_mem_top
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (line : M.data.incidence.Line) :
    line ∈ M.data.layers.linesOccurringAt M.data.layers.bounds.top := by
  rw [M.data.layers.mem_linesOccurringAt]
  constructor
  · exact AtomLayer.le_upper (M.data.layers.startLayer line)
  · cases hfinish : M.data.layers.finishLayer line with
    | rootSentinel => trivial
    | physical finish =>
        change M.data.layers.bounds.ellHi ≤ finish.1
        have hlower := AtomLayer.lower_le finish
        have hbounds : M.data.layers.bounds.ellLo =
            M.data.layers.bounds.ellHi :=
          hsingle.1.trans hsingle.2.symm
        omega

/-- The unique physical layer contains every atom identity. -/
theorem definition57320_atomsAt_top_eq_atomFinset
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.layers.atomsAt M.data.layers.bounds.top =
      M.data.incidence.atomFinset := by
  ext atom
  simp [definition57320_atomLayer_eq_top hsingle atom]

/-- Any two members of a finite chain lie in the equivalence relation
generated by its step relation. -/
theorem definition57320_eqvGen_of_mem_of_isChain
    {α : Type*} {R : α → α → Prop}
    (list : List α) (hchain : list.IsChain R)
    {first second : α} (hfirst : first ∈ list)
    (hsecond : second ∈ list) :
    Relation.EqvGen R first second := by
  induction list generalizing first second with
  | nil => simp at hfirst
  | cons head tail ih =>
      cases tail with
      | nil =>
          simp only [List.mem_singleton] at hfirst hsecond
          subst first
          subst second
          exact Relation.EqvGen.refl _
      | cons next rest =>
          have hparts : R head next ∧
              (next :: rest).IsChain R := by
            simpa only [List.isChain_cons_cons] using hchain
          rcases List.mem_cons.mp hfirst with hfirstHead | hfirstTail
          · subst first
            rcases List.mem_cons.mp hsecond with hsecondHead | hsecondTail
            · subst second
              exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.rel _ _ hparts.1)
                (ih hparts.2 (by simp) hsecondTail)
          · rcases List.mem_cons.mp hsecond with hsecondHead | hsecondTail
            · subst second
              exact Relation.EqvGen.symm _ _
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ hparts.1)
                  (ih hparts.2 (by simp) hfirstTail))
            · exact ih hparts.2 hfirstTail hsecondTail

/-- Two atoms incident to the same certified particle line lie in one bond
component of the complete atom carrier. -/
theorem definition57320_sameBondComponentWithin_atomFinset_of_atomOnLine
    (M : LabeledMolecule)
    (line : M.data.incidence.Line)
    {first second : M.data.incidence.Atom}
    (hfirst : M.data.incidence.AtomOnLine first line)
    (hsecond : M.data.incidence.AtomOnLine second line) :
    M.data.incidence.SameBondComponentWithin
      M.data.incidence.atomFinset
      ⟨first, by simp⟩ ⟨second, by simp⟩ := by
  rcases hfirst with ⟨firstPort, hfirstAtom, hfirstOwner⟩
  rcases hsecond with ⟨secondPort, hsecondAtom, hsecondOwner⟩
  have hbottom : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hfirstEdgeMem : M.data.incidence.portEdge firstPort ∈
        M.data.incidence.edgesOfLine line :=
      (M.data.incidence.mem_edgesOfLine line
        (M.data.incidence.portEdge firstPort)).mpr hfirstOwner
    rw [M.wellFormed.linePathWellFormed.edgesOfLine_eq_singleton_of_bottom_emptyEnd
      line hempty] at hfirstEdgeMem
    have hfirstEdge : M.data.incidence.portEdge firstPort =
        (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
      simpa using hfirstEdgeMem
    have hportMem : firstPort ∈ M.data.incidence.portsOfEdge
        (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
      rw [M.data.incidence.mem_portsOfEdge]
      exact hfirstEdge
    rw [M.data.incidence.portsOfEdge_eq_empty_of_emptyEnd
      M.wellFormed.linePathWellFormed.emptyEndArity hempty] at hportMem
    simp at hportMem
  obtain ⟨htop, start, walk, _hedgesNodup, _hatomsNodup,
      hwalkEdges⟩ :=
    M.wellFormed.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd
      line hbottom
  have atom_mem_walk_of_port
      (port : M.data.incidence.Port)
      (atom : M.data.incidence.Atom)
      (hportAtom : M.data.incidence.portAtom port = atom)
      (howner : M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge port) = line) :
      atom ∈ walk.atoms := by
    have hedge : M.data.incidence.portEdge port ∈ walk.edges := by
      have hedgeFinset : M.data.incidence.portEdge port ∈
          walk.edges.toFinset := by
        rw [hwalkEdges, M.data.incidence.mem_edgesOfLine]
        exact howner
      simpa using hedgeFinset
    have hincidence : M.data.incidence.EdgeAtAtomOnSide atom
        (M.data.incidence.portSide port)
        (M.data.incidence.portEdge port) := by
      rw [M.data.incidence.edgeAtAtomOnSide_iff]
      exact ⟨port, hportAtom, rfl, rfl⟩
    cases hside : M.data.incidence.portSide port with
    | bottom =>
        rw [hside] at hincidence
        rcases M.wellFormed.linePathWellFormed.exists_transition_or_eq_top_of_bottom_incidence
              walk hedge hincidence with htransition | hedgeTop
        · rcases htransition with ⟨upper, htransition⟩
          exact walk.atom_mem_atoms_of_mem_transitions htransition
        · rw [hedgeTop] at hincidence
          exact False.elim
            (M.wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
                (M.wellFormed.lineEndWellFormed.topEndOf line).2
                htop atom hincidence)
    | top =>
        rw [hside] at hincidence
        rcases M.wellFormed.linePathWellFormed.eq_incoming_or_exists_transition_of_top_incidence
              walk hedge hincidence with hedgeBottom | htransition
        · rw [hedgeBottom] at hincidence
          exact False.elim
            (M.wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_top_of_bottomEnd
                (M.wellFormed.lineEndWellFormed.bottomEndOf line).2
                hbottom atom hincidence)
        · rcases htransition with ⟨lower, htransition⟩
          exact walk.atom_mem_atoms_of_mem_transitions htransition
  have hfirstMem := atom_mem_walk_of_port
    firstPort first hfirstAtom hfirstOwner
  have hsecondMem := atom_mem_walk_of_port
    secondPort second hsecondAtom hsecondOwner
  have hchain : walk.atoms.IsChain M.data.incidence.BondAdjacent :=
    walk.atoms_isChain_child.imp fun ⦃_ _⦄ hchild => Or.inr hchild
  have hraw : Relation.EqvGen M.data.incidence.BondAdjacent
      first second :=
    definition57320_eqvGen_of_mem_of_isChain walk.atoms hchain hfirstMem
      hsecondMem
  have liftEqv : ∀ {first second : M.data.incidence.Atom},
      Relation.EqvGen M.data.incidence.BondAdjacent first second →
        M.data.incidence.SameBondComponentWithin
          M.data.incidence.atomFinset
          ⟨first, by simp⟩ ⟨second, by simp⟩ := by
    intro first second hsame
    induction hsame with
    | rel first second hadjacent =>
        exact Relation.EqvGen.rel _ _ hadjacent
    | refl atom => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact liftEqv hraw

/-- A canonical incident edge selected from the first bottom port of an
atom. -/
def definition57320EdgeOfAtom (M : LabeledMolecule)
    (atom : M.data.incidence.Atom) : M.data.incidence.Edge :=
  M.data.incidence.portEdge
    (M.data.incidence.bottomPortPair
      M.wellFormed.atomsHaveTwoBottomPorts atom).first

/-- The canonical atom edge is incident on its bottom side. -/
theorem definition57320_edgeOfAtom_incident (M : LabeledMolecule)
    (atom : M.data.incidence.Atom) :
    M.data.incidence.EdgeAtAtomOnSide atom .bottom
      (definition57320EdgeOfAtom M atom) := by
  exact RawIncidence.edgeAtAtomOnBottom_portEdge
    (M.data.incidence.bottomPortPair
      M.wellFormed.atomsHaveTwoBottomPorts atom).first_mem

/-- The complete molecule component canonically owned by an atom. -/
def definition57320ComponentOfAtom (M : LabeledMolecule)
    (atom : M.data.incidence.Atom) : Definition57ExactComponent M :=
  M.data.incidence.moleculeComponentOfEdge
    (definition57320EdgeOfAtom M atom)

/-- Every edge incidence at an atom has the atom's canonical complete
component owner. -/
theorem definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
    (M : LabeledMolecule) (atom : M.data.incidence.Atom)
    (side : Side) (edge : M.data.incidence.Edge)
    (hincidence : M.data.incidence.EdgeAtAtomOnSide atom side edge) :
    M.data.incidence.moleculeComponentOfEdge edge =
      definition57320ComponentOfAtom M atom := by
  rw [definition57320ComponentOfAtom,
    M.data.incidence.moleculeComponentOfEdge_eq_iff]
  exact Relation.EqvGen.rel _ _
    ⟨atom, side, .bottom, hincidence,
      definition57320_edgeOfAtom_incident M atom⟩

/-- Every particle line incident to an atom has the atom's canonical
complete-component owner. -/
theorem definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
    (M : LabeledMolecule) (atom : M.data.incidence.Atom)
    (line : M.data.incidence.Line)
    (hline : M.data.incidence.AtomOnLine atom line) :
    definition57ExactComponentOfLine M line =
      definition57320ComponentOfAtom M atom := by
  rcases hline with ⟨port, hportAtom, hportOwner⟩
  have hincidence : M.data.incidence.EdgeAtAtomOnSide atom
      (M.data.incidence.portSide port)
      (M.data.incidence.portEdge port) := by
    rw [M.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, hportAtom, rfl, rfl⟩
  exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed line
      (M.data.incidence.portEdge port) hportOwner).symm.trans
        (definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
          M atom (M.data.incidence.portSide port)
          (M.data.incidence.portEdge port) hincidence)

/-- Bond-adjacent atoms have the same canonical complete-component
owner. -/
theorem definition57320_componentOfAtom_eq_of_bondAdjacent
    (M : LabeledMolecule) {first second : M.data.incidence.Atom}
    (hadjacent : M.data.incidence.BondAdjacent first second) :
    definition57320ComponentOfAtom M first =
      definition57320ComponentOfAtom M second := by
  rcases hadjacent with hparent | hparent
  · rcases hparent with ⟨edge, hedgeForm, hfirst, hsecond⟩
    exact (definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
      M first .bottom edge hfirst).symm.trans
        (definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
          M second .top edge hsecond)
  · rcases hparent with ⟨edge, hedgeForm, hsecond, hfirst⟩
    exact (definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
      M first .top edge hfirst).symm.trans
        (definition57320_componentOfEdge_eq_componentOfAtom_of_incidence
          M second .bottom edge hsecond)

/-- Bond connectivity inside any selected atom set implies equality of the
canonical complete-component owners. -/
theorem definition57320_componentOfAtom_eq_of_sameBondComponentWithin
    (M : LabeledMolecule) (atoms : Finset M.data.incidence.Atom)
    {first second : M.data.incidence.AtomIn atoms}
    (hsame : M.data.incidence.SameBondComponentWithin
      atoms first second) :
    definition57320ComponentOfAtom M first.1 =
      definition57320ComponentOfAtom M second.1 := by
  induction hsame with
  | rel first second hadjacent =>
      exact definition57320_componentOfAtom_eq_of_bondAdjacent
        M hadjacent
  | refl atom => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Connection of two lines through an atom set implies equality of their
complete molecule component owners. -/
theorem definition57320_componentOfLine_eq_of_linesConnectedVia
    (M : LabeledMolecule) (atoms : Finset M.data.incidence.Atom)
    {first second : M.data.incidence.Line}
    (hconnected : M.data.incidence.LinesConnectedVia
      atoms first second) :
    definition57ExactComponentOfLine M first =
      definition57ExactComponentOfLine M second := by
  rcases hconnected with
    ⟨firstAtom, secondAtom, hfirstMem, hsecondMem,
      hfirstLine, hsecondLine, hsame⟩
  exact (definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
    M firstAtom first hfirstLine).trans
      ((definition57320_componentOfAtom_eq_of_sameBondComponentWithin
        M atoms hsame).trans
        (definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
          M secondAtom second hsecondLine).symm)

/-- In the unique physical layer, connection of particle lines through the
layer atom set is transitive. -/
theorem definition57320_linesConnectedVia_trans
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    {first middle second : M.data.incidence.Line}
    (hfirst : M.data.incidence.LinesConnectedVia
      (M.data.layers.atomsAt M.data.layers.bounds.top) first middle)
    (hsecond : M.data.incidence.LinesConnectedVia
      (M.data.layers.atomsAt M.data.layers.bounds.top) middle second) :
    M.data.incidence.LinesConnectedVia
      (M.data.layers.atomsAt M.data.layers.bounds.top) first second := by
  have hfirst' : M.data.incidence.LinesConnectedVia
      M.data.incidence.atomFinset first middle := by
    simpa [definition57320_atomsAt_top_eq_atomFinset hsingle] using hfirst
  have hsecond' : M.data.incidence.LinesConnectedVia
      M.data.incidence.atomFinset middle second := by
    simpa [definition57320_atomsAt_top_eq_atomFinset hsingle] using hsecond
  rcases hfirst' with
    ⟨firstAtom, firstMiddleAtom, hfirstMem, hfirstMiddleMem,
      hfirstLine, hfirstMiddleLine, hsameFirst⟩
  rcases hsecond' with
    ⟨secondMiddleAtom, secondAtom, hsecondMiddleMem, hsecondMem,
      hsecondMiddleLine, hsecondLine, hsameSecond⟩
  have hmiddle : M.data.incidence.SameBondComponentWithin
      M.data.incidence.atomFinset
      ⟨firstMiddleAtom, hfirstMiddleMem⟩
      ⟨secondMiddleAtom, hsecondMiddleMem⟩ := by
    simpa using
      (definition57320_sameBondComponentWithin_atomFinset_of_atomOnLine
        M middle hfirstMiddleLine hsecondMiddleLine)
  have hresult : M.data.incidence.LinesConnectedVia
      M.data.incidence.atomFinset first second := by
    refine ⟨firstAtom, secondAtom, hfirstMem, hsecondMem,
    hfirstLine, hsecondLine, ?_⟩
    exact Relation.EqvGen.trans _ _ _ hsameFirst
      (Relation.EqvGen.trans _ _ _ hmiddle hsameSecond)
  simpa [definition57320_atomsAt_top_eq_atomFinset hsingle] using hresult

/-- Complete edge connectivity in one physical layer either preserves the
particle-line identity or connects the two distinct line owners through the
layer atom set. -/
theorem definition57320_sameMoleculeComponent_to_eq_or_linesConnectedVia
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.incidence.Edge}
    (hsame : M.data.incidence.SameMoleculeComponent first second) :
    M.data.incidence.lineOfEdge first =
        M.data.incidence.lineOfEdge second ∨
      M.data.incidence.LinesConnectedVia
        (M.data.layers.atomsAt M.data.layers.bounds.top)
        (M.data.incidence.lineOfEdge first)
        (M.data.incidence.lineOfEdge second) := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with
        ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
      right
      refine ⟨atom, atom,
        (M.data.layers.mem_atomsAt M.data.layers.bounds.top atom).mpr
          (definition57320_atomLayer_eq_top hsingle atom),
        (M.data.layers.mem_atomsAt M.data.layers.bounds.top atom).mpr
          (definition57320_atomLayer_eq_top hsingle atom),
        M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hfirst,
        M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hsecond,
        Relation.EqvGen.refl _⟩
  | refl edge => exact Or.inl rfl
  | symm first second _ ih =>
      rcases ih with hlines | hconnected
      · exact Or.inl hlines.symm
      · exact Or.inr (M.data.incidence.linesConnectedVia_symm
          (M.data.layers.atomsAt M.data.layers.bounds.top) hconnected)
  | trans first middle second _ _ ih₁ ih₂ =>
      rcases ih₁ with hfirstMiddle | hfirstMiddle <;>
        rcases ih₂ with hmiddleSecond | hmiddleSecond
      · exact Or.inl (hfirstMiddle.trans hmiddleSecond)
      · right
        rw [hfirstMiddle]
        exact hmiddleSecond
      · right
        rw [← hmiddleSecond]
        exact hfirstMiddle
      · exact Or.inr (definition57320_linesConnectedVia_trans
          hsingle hfirstMiddle hmiddleSecond)

/-- Equality of complete line-component owners is exactly equality of the
line identities or connection through the unique layer atom set. -/
theorem definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (first second : M.data.incidence.Line) :
    definition57ExactComponentOfLine M first =
        definition57ExactComponentOfLine M second ↔
      first = second ∨
        M.data.incidence.LinesConnectedVia
          (M.data.layers.atomsAt M.data.layers.bounds.top) first second := by
  constructor
  · intro hcomponents
    have hsame : M.data.incidence.SameMoleculeComponent
        (M.wellFormed.lineEndWellFormed.bottomEndOf first).1
        (M.wellFormed.lineEndWellFormed.bottomEndOf second).1 := by
      rw [← M.data.incidence.moleculeComponentOfEdge_eq_iff]
      exact hcomponents
    have hlines :=
      definition57320_sameMoleculeComponent_to_eq_or_linesConnectedVia
        hsingle hsame
    simpa [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using
      hlines
  · rintro (rfl | hconnected)
    · rfl
    · exact definition57320_componentOfLine_eq_of_linesConnectedVia
        M (M.data.layers.atomsAt M.data.layers.bounds.top) hconnected

/-- Raw particle lines are canonically equivalent to lines occurring in the
unique layer. -/
def definition57320LineEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.incidence.Line ≃
      M.data.ExactLayerLine M.data.layers.bounds.top where
  toFun := fun line => ⟨line, definition57320_line_mem_top hsingle line⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Global deleted-cluster connectivity maps to retained-C connectivity of
the line owners in the unique layer. -/
theorem definition57320_sameDeletedCluster_to_exactLayer
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.incidence.Edge}
    (hsame : M.data.incidence.SameDeletedCluster first second) :
    M.data.ExactSameLayerCluster M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge first))
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge second)) := by
  induction hsame with
  | rel first second hadj =>
      rcases hadj with hC | hO
      · rcases hC with
          ⟨atom, firstSide, secondSide, hatomKind, hfirst, hsecond⟩
        apply Relation.EqvGen.rel
        exact ⟨atom, definition57320_atomLayer_eq_top hsingle atom,
          hatomKind,
          M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hfirst,
          M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hsecond⟩
      · have hlineValue : M.data.incidence.lineOfEdge first =
            M.data.incidence.lineOfEdge second := by
          rcases hO with ⟨_atom, _hatomKind, hserial⟩ |
              ⟨_atom, _hatomKind, hserial⟩
          · exact hserial.2.2
          · exact hserial.2.2.symm
        have hline : definition57320LineEquiv hsingle
              (M.data.incidence.lineOfEdge first) =
            definition57320LineEquiv hsingle
              (M.data.incidence.lineOfEdge second) :=
          Subtype.ext hlineValue
        rw [hline]
        exact Relation.EqvGen.refl _
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The global deleted-cluster owner of a line respects exact unique-layer
retained-C connectivity. -/
theorem definition57320_exactLayerSame_clusterOfLine_eq
    {ell : ℕ} {M : LabeledMolecule}
    (_hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.ExactLayerLine M.data.layers.bounds.top}
    (hsame : M.data.ExactSameLayerCluster
      M.data.layers.bounds.top first second) :
    definition57ExactClusterOfLine M first.1 =
      definition57ExactClusterOfLine M second.1 := by
  induction hsame with
  | rel first second hadj =>
      rcases hadj with
        ⟨atom, _hatomLayer, hatomKind, hfirst, hsecond⟩
      rcases hfirst with ⟨firstPort, hfirstAtom, hfirstLine⟩
      rcases hsecond with ⟨secondPort, hsecondAtom, hsecondLine⟩
      have hfirstIncidence : M.data.incidence.EdgeAtAtomOnSide atom
          (M.data.incidence.portSide firstPort)
          (M.data.incidence.portEdge firstPort) := by
        rw [M.data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨firstPort, hfirstAtom, rfl, rfl⟩
      have hsecondIncidence : M.data.incidence.EdgeAtAtomOnSide atom
          (M.data.incidence.portSide secondPort)
          (M.data.incidence.portEdge secondPort) := by
        rw [M.data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨secondPort, hsecondAtom, rfl, rfl⟩
      have hedgeOwners : definition57ExactClusterOfEdge M
            (M.data.incidence.portEdge firstPort) =
          definition57ExactClusterOfEdge M
            (M.data.incidence.portEdge secondPort) := by
        rw [definition57ExactClusterOfEdge, definition57ExactClusterOfEdge,
          M.data.incidence.deletedClusterOfEdge_eq_iff]
        exact Relation.EqvGen.rel _ _ (Or.inl
          ⟨atom, M.data.incidence.portSide firstPort,
            M.data.incidence.portSide secondPort, hatomKind,
            hfirstIncidence, hsecondIncidence⟩)
      exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
        M first.1 (M.data.incidence.portEdge firstPort) hfirstLine).symm.trans
          (hedgeOwners.trans
            (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
              M second.1 (M.data.incidence.portEdge secondPort) hsecondLine))
  | refl line => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical equivalence between the global edge quotient and the exact
unique-layer cluster quotient. -/
def definition57320ClusterEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    Definition57ExactCluster M ≃
      M.data.ExactLayerCluster M.data.layers.bounds.top where
  toFun := Quotient.map
    (fun edge => definition57320LineEquiv hsingle
      (M.data.incidence.lineOfEdge edge))
    (fun _ _ hsame =>
      definition57320_sameDeletedCluster_to_exactLayer hsingle hsame)
  invFun := Quotient.map
    (fun line =>
      (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1)
    (fun first second hsame => by
      apply (M.data.incidence.deletedClusterOfEdge_eq_iff
        (M.wellFormed.lineEndWellFormed.bottomEndOf first.1).1
        (M.wellFormed.lineEndWellFormed.bottomEndOf second.1).1).mp
      exact definition57320_exactLayerSame_clusterOfLine_eq hsingle hsame)
  left_inv := by
    intro cluster
    refine Quotient.inductionOn cluster ?_
    intro edge
    exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
      M (M.data.incidence.lineOfEdge edge) edge rfl).symm
  right_inv := by
    intro cluster
    refine Quotient.inductionOn cluster ?_
    intro line
    apply Quotient.sound
    have hline : definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge
            (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1) = line := by
      apply Subtype.ext
      exact M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line.1
    change M.data.ExactSameLayerCluster M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge
          (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1)) line
    rw [hline]
    exact Relation.EqvGen.refl _

@[simp]
theorem definition57320ClusterEquiv_clusterOfEdge
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (edge : M.data.incidence.Edge) :
    definition57320ClusterEquiv hsingle
        (definition57ExactClusterOfEdge M edge) =
      M.data.exactLayerClusterOfLine M.data.layers.bounds.top
        (definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge edge)) :=
  rfl

@[simp]
theorem definition57320ClusterEquiv_clusterOfLine
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (line : M.data.incidence.Line) :
    definition57320ClusterEquiv hsingle
        (definition57ExactClusterOfLine M line) =
      M.data.exactLayerClusterOfLine M.data.layers.bounds.top
        (definition57320LineEquiv hsingle line) := by
  change M.data.exactLayerClusterOfLine M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge
          (M.wellFormed.lineEndWellFormed.bottomEndOf line).1)) = _
  congr 1
  apply Subtype.ext
  exact M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line

/-- Global complete-molecule connectivity maps to complete connectivity of
the line owners in the unique layer. -/
theorem definition57320_sameMoleculeComponent_to_exactLayer
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.incidence.Edge}
    (hsame : M.data.incidence.SameMoleculeComponent first second) :
    M.data.ExactSameLayerComponent M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge first))
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge second)) := by
  induction hsame with
  | rel first second hadj =>
      rcases hadj with
        ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
      apply Relation.EqvGen.rel
      exact ⟨atom, definition57320_atomLayer_eq_top hsingle atom,
        M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hfirst,
        M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hsecond⟩
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Complete connectivity of occurring lines in the unique layer implies
equality of their global complete-component owners. -/
theorem definition57320_exactLayerSame_componentOfLine_eq
    {ell : ℕ} {M : LabeledMolecule}
    (_hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.ExactLayerLine M.data.layers.bounds.top}
    (hsame : M.data.ExactSameLayerComponent
      M.data.layers.bounds.top first second) :
    definition57ExactComponentOfLine M first.1 =
      definition57ExactComponentOfLine M second.1 := by
  induction hsame with
  | rel first second hadj =>
      rcases hadj with ⟨atom, _hatomLayer, hfirst, hsecond⟩
      rcases hfirst with ⟨firstPort, hfirstAtom, hfirstLine⟩
      rcases hsecond with ⟨secondPort, hsecondAtom, hsecondLine⟩
      have hfirstIncidence : M.data.incidence.EdgeAtAtomOnSide atom
          (M.data.incidence.portSide firstPort)
          (M.data.incidence.portEdge firstPort) := by
        rw [M.data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨firstPort, hfirstAtom, rfl, rfl⟩
      have hsecondIncidence : M.data.incidence.EdgeAtAtomOnSide atom
          (M.data.incidence.portSide secondPort)
          (M.data.incidence.portEdge secondPort) := by
        rw [M.data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨secondPort, hsecondAtom, rfl, rfl⟩
      have hedgeComponents :
          M.data.incidence.moleculeComponentOfEdge
              (M.data.incidence.portEdge firstPort) =
            M.data.incidence.moleculeComponentOfEdge
              (M.data.incidence.portEdge secondPort) := by
        rw [M.data.incidence.moleculeComponentOfEdge_eq_iff]
        exact Relation.EqvGen.rel _ _
          ⟨atom, M.data.incidence.portSide firstPort,
            M.data.incidence.portSide secondPort,
            hfirstIncidence, hsecondIncidence⟩
      exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
          M.wellFormed.linePathWellFormed first.1
          (M.data.incidence.portEdge firstPort) hfirstLine).symm.trans
        (hedgeComponents.trans
          (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
              M.wellFormed.linePathWellFormed second.1
              (M.data.incidence.portEdge secondPort) hsecondLine))
  | refl line => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical equivalence between the global complete-component quotient and
the exact unique-layer complete-component quotient. -/
def definition57320ComponentEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    Definition57ExactComponent M ≃
      M.data.ExactLayerComponent M.data.layers.bounds.top where
  toFun := Quotient.map
    (fun edge => definition57320LineEquiv hsingle
      (M.data.incidence.lineOfEdge edge))
    (fun _ _ hsame =>
      definition57320_sameMoleculeComponent_to_exactLayer hsingle hsame)
  invFun := Quotient.map
    (fun line =>
      (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1)
    (fun first second hsame => by
      apply (M.data.incidence.moleculeComponentOfEdge_eq_iff
        (M.wellFormed.lineEndWellFormed.bottomEndOf first.1).1
        (M.wellFormed.lineEndWellFormed.bottomEndOf second.1).1).mp
      exact definition57320_exactLayerSame_componentOfLine_eq
        hsingle hsame)
  left_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro edge
    exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        M.wellFormed.linePathWellFormed
        (M.data.incidence.lineOfEdge edge) edge rfl).symm
  right_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro line
    apply Quotient.sound
    have hline : definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge
            (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1) = line := by
      apply Subtype.ext
      exact M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line.1
    change M.data.ExactSameLayerComponent M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge
          (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1)) line
    rw [hline]
    exact Relation.EqvGen.refl _

@[simp]
theorem definition57320ComponentEquiv_componentOfEdge
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (edge : M.data.incidence.Edge) :
    definition57320ComponentEquiv hsingle
        (M.data.incidence.moleculeComponentOfEdge edge) =
      M.data.exactLayerComponentOfLine M.data.layers.bounds.top
        (definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge edge)) :=
  rfl

@[simp]
theorem definition57320ComponentEquiv_componentOfLine
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (line : M.data.incidence.Line) :
    definition57320ComponentEquiv hsingle
        (definition57ExactComponentOfLine M line) =
      M.data.exactLayerComponentOfLine M.data.layers.bounds.top
        (definition57320LineEquiv hsingle line) := by
  change M.data.exactLayerComponentOfLine M.data.layers.bounds.top
      (definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge
          (M.wellFormed.lineEndWellFormed.bottomEndOf line).1)) = _
  congr 1
  apply Subtype.ext
  exact M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line

/-- The canonical cluster equivalence preserves the particle-line fiber
cardinality. -/
theorem definition57320ClusterParticleNumber_map
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster =
      M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) := by
  classical
  rw [definition57ExactClusterParticleNumber,
    MoleculeData.exactLayerClusterParticleNumber]
  apply Finset.card_bij
      (fun line _ => definition57320LineEquiv hsingle line)
  · intro line hline
    rw [M.data.mem_exactLayerClusterLines]
    rw [← definition57320ClusterEquiv_clusterOfLine]
    exact congrArg (definition57320ClusterEquiv hsingle)
      ((definition57_mem_exactClusterLines_iff M cluster line).mp hline)
  · intro first _ second _ heq
    exact (definition57320LineEquiv hsingle).injective heq
  · intro line hline
    let source := (definition57320LineEquiv hsingle).symm line
    refine ⟨source, ?_, ?_⟩
    · rw [definition57_mem_exactClusterLines_iff]
      apply (definition57320ClusterEquiv hsingle).injective
      rw [definition57320ClusterEquiv_clusterOfLine]
      simpa [source] using
        (M.data.mem_exactLayerClusterLines
          M.data.layers.bounds.top
          (definition57320ClusterEquiv hsingle cluster) line).mp hline
    · exact (definition57320LineEquiv hsingle).apply_symm_apply line

/-- The canonical cluster and component equivalences commute with the
cluster-to-component ownership maps. -/
theorem definition57320_componentEquiv_clusterOwner
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    definition57320ComponentEquiv hsingle
        (definition57ExactComponentOfCluster M cluster) =
      M.data.exactLayerClusterToComponent M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

/-- The canonical carrier equivalences preserve the number of deleted
clusters owned by each complete component. -/
theorem definition57320ComponentClusterNumber_map
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (component : Definition57ExactComponent M) :
    definition57ExactComponentClusterNumber M component =
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top
        (definition57320ComponentEquiv hsingle component) := by
  classical
  rw [definition57ExactComponentClusterNumber,
    MoleculeData.exactLayerComponentClusterNumber]
  apply Finset.card_bij
      (fun cluster _ => definition57320ClusterEquiv hsingle cluster)
  · intro cluster hcluster
    rw [M.data.mem_exactLayerClustersInComponent,
      ← definition57320_componentEquiv_clusterOwner]
    exact congrArg (definition57320ComponentEquiv hsingle)
      ((definition57_mem_exactClustersInComponent_iff
        M component cluster).mp hcluster)
  · intro first _ second _ heq
    exact (definition57320ClusterEquiv hsingle).injective heq
  · intro cluster hcluster
    let source := (definition57320ClusterEquiv hsingle).symm cluster
    refine ⟨source, ?_, ?_⟩
    · rw [definition57_mem_exactClustersInComponent_iff]
      apply (definition57320ComponentEquiv hsingle).injective
      rw [definition57320_componentEquiv_clusterOwner]
      simpa [source] using
        (M.data.mem_exactLayerClustersInComponent
          M.data.layers.bounds.top
          (definition57320ComponentEquiv hsingle component) cluster).mp
            hcluster
    · exact (definition57320ClusterEquiv hsingle).apply_symm_apply cluster

/-- In one physical layer, the global O-atom carrier is canonically
equivalent to the layer O-atom carrier. -/
def definition57320OAtomEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.incidence.OAtom ≃
      M.data.LayerOAtom M.data.layers.bounds.top where
  toFun := fun atom =>
    ⟨atom, definition57320_atomLayer_eq_top hsingle atom.1⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- A bottom branch has the same cluster owner in the global and exact
unique-layer presentations. -/
theorem definition57320_exactLayerClusterOfOBottomPort_eq
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (atom : M.data.incidence.OAtom)
    (port : M.data.ExactLayerOBottomPort M.data.layers.bounds.top
      (definition57320OAtomEquiv hsingle atom)) :
    M.data.exactLayerClusterOfOBottomPort M.wellFormed
        M.data.layers.bounds.top
        (definition57320OAtomEquiv hsingle atom) port =
      definition57320ClusterEquiv hsingle
        (M.data.incidence.deletedClusterOfBottomPort port.1) := by
  unfold MoleculeData.exactLayerClusterOfOBottomPort
  unfold RawIncidence.deletedClusterOfBottomPort
  change M.data.exactLayerClusterOfLine M.data.layers.bounds.top
      (M.data.exactLayerLineOfAtomOnLine M.wellFormed
        M.data.layers.bounds.top
        (definition57320OAtomEquiv hsingle atom).1.1
        (definition57320OAtomEquiv hsingle atom).2
        (M.data.incidence.lineOfEdge
          (M.data.incidence.portEdge port.1))
        (M.data.atomOnLine_lineOfEdge_portEdge port.2)) =
    definition57320ClusterEquiv hsingle
      (definition57ExactClusterOfEdge M
        (M.data.incidence.portEdge port.1))
  rw [definition57320ClusterEquiv_clusterOfEdge]
  congr 1

/-- The two literal auxiliary cluster multigraphs are canonically
isomorphic in one physical layer.  O-atom identities, including loops and
parallel edges, are preserved. -/
def definition57320AuxiliaryClusterGraphIso
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    FiniteUndirectedMultigraphIso
      (M.data.incidence.deletedClusterGraph
        M.wellFormed.atomsHaveTwoBottomPorts)
      (M.data.exactLayerAuxiliaryClusterMultigraph M.wellFormed
        M.data.layers.bounds.top) where
  vertexEquiv := definition57320ClusterEquiv hsingle
  edgeEquiv := definition57320OAtomEquiv hsingle
  endpoints_map := by
    intro atom
    let pair := M.data.incidence.bottomPortPair
      M.wellFormed.atomsHaveTwoBottomPorts atom.1
    change M.data.exactLayerAuxiliaryClusterEndpoints M.wellFormed
        M.data.layers.bounds.top
        (definition57320OAtomEquiv hsingle atom) =
      Sym2.map (definition57320ClusterEquiv hsingle)
        (M.data.incidence.deletedClusterEndpoints
          M.wellFormed.atomsHaveTwoBottomPorts atom)
    rw [M.data.exactLayerAuxiliaryClusterEndpoints_eq_pair
        M.wellFormed M.data.layers.bounds.top
        (definition57320OAtomEquiv hsingle atom) pair,
      M.data.incidence.deletedClusterEndpoints_eq_pair
        M.wellFormed.atomsHaveTwoBottomPorts atom pair]
    change Sym2.mk
        (M.data.exactLayerClusterOfOBottomPort M.wellFormed
          M.data.layers.bounds.top
          (definition57320OAtomEquiv hsingle atom)
          ⟨pair.first, pair.first_mem⟩)
        (M.data.exactLayerClusterOfOBottomPort M.wellFormed
          M.data.layers.bounds.top
          (definition57320OAtomEquiv hsingle atom)
          ⟨pair.second, pair.second_mem⟩) =
      Sym2.mk
        (definition57320ClusterEquiv hsingle
          (M.data.incidence.deletedClusterOfBottomPort pair.first))
        (definition57320ClusterEquiv hsingle
          (M.data.incidence.deletedClusterOfBottomPort pair.second))
    rw [definition57320_exactLayerClusterOfOBottomPort_eq,
      definition57320_exactLayerClusterOfOBottomPort_eq]

/-- Definition 5.7's and corrected Definition 3.20's auxiliary forest
clauses agree canonically in one physical layer. -/
theorem definition57320ClusterGraphForest_iff
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    Definition57ExactClusterGraphIsForest M ↔
      M.data.ExactLayerClusterGraphIsForest M.wellFormed
        M.data.layers.bounds.top :=
  (definition57320AuxiliaryClusterGraphIso hsingle).isForest_iff

/-! ### Canonical retained-bond carriers in one physical layer -/

/-- Global maximal-ov-segment connectivity is same-layer connectivity when
every atom lies in the unique physical layer. -/
theorem definition57320_sameLayerOvSegment_of_sameMaximalOvSegment
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    {first second : M.data.incidence.Edge}
    (hsame : M.data.incidence.SameMaximalOvSegment first second) :
    M.data.SameLayerOvSegment M.data.layers.bounds.top first second := by
  induction hsame with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
      apply Relation.EqvGen.trans _ _ _ ih
      apply Relation.EqvGen.rel
      rcases hstep with
        ⟨atom, hatomKind, hserial⟩ | ⟨atom, hatomKind, hserial⟩
      · exact ⟨atom, definition57320_atomLayer_eq_top hsingle atom,
          hatomKind, Or.inl hserial⟩
      · exact ⟨atom, definition57320_atomLayer_eq_top hsingle atom,
          hatomKind, Or.inr hserial⟩

/-- Every global retained C-skeleton bond belongs to the unique induced
layer skeleton. -/
theorem definition57320_isLayerCSkeletonBond
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    M.data.IsLayerCSkeletonBond M.wellFormed
      M.data.layers.bounds.top bond := by
  refine ⟨?_, ?_⟩
  · intro atom _hatom
    exact definition57320_atomLayer_eq_top hsingle atom.1
  · let segment := M.data.incidence.orientedCSkeletonEdge
      M.wellFormed.linePathWellFormed bond.1
    exact definition57320_sameLayerOvSegment_of_sameMaximalOvSegment
      hsingle
      (segment.sameMaximalOvSegment_firstEdge_of_mem
        segment.lastEdge_mem)

/-- Global retained-bond identities are canonically equivalent to the bond
identities of the unique induced layer. -/
def definition57320CSkeletonBondEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.incidence.CSkeletonBond M.wellFormed.linePathWellFormed ≃
      M.data.LayerCSkeletonBond M.wellFormed
        M.data.layers.bounds.top where
  toFun := fun bond =>
    ⟨bond, definition57320_isLayerCSkeletonBond hsingle bond⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- The canonical global and unique-layer lower endpoint selectors name the
same retained C-atom. -/
theorem definition57320_layerBondLowerCAtom_eq_global
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    M.data.layerCSkeletonBondLowerCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320CSkeletonBondEquiv hsingle bond) =
      definition57ExactBondLowerCAtom
        M.wellFormed.linePathWellFormed bond := by
  apply Subtype.ext
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.data.layerCSkeletonBondLowerCAtom_mem M.wellFormed
        M.data.layers.bounds.top
        (definition57320CSkeletonBondEquiv hsingle bond))
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondLowerCAtom_mem
        M.wellFormed.linePathWellFormed bond)

/-- The canonical global and unique-layer upper endpoint selectors name the
same retained C-atom. -/
theorem definition57320_layerBondUpperCAtom_eq_global
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    M.data.layerCSkeletonBondUpperCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320CSkeletonBondEquiv hsingle bond) =
      definition57ExactBondUpperCAtom
        M.wellFormed.linePathWellFormed bond := by
  apply Subtype.ext
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.data.layerCSkeletonBondUpperCAtom_mem M.wellFormed
        M.data.layers.bounds.top
        (definition57320CSkeletonBondEquiv hsingle bond))
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondUpperCAtom_mem
        M.wellFormed.linePathWellFormed bond)

/-- In one physical layer, retained global C-atoms are canonically
equivalent to retained layer C-atoms. -/
def definition57320CAtomEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.incidence.CAtom ≃
      M.data.LayerCAtom M.data.layers.bounds.top where
  toFun := fun atom =>
    ⟨atom, definition57320_atomLayer_eq_top hsingle atom.1⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- A retained C-atom belonging to a global exact cluster belongs to the
image exact layer cluster. -/
theorem definition57320_exactLayerClusterOfCAtom_eq
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M)
    (atom : Definition57ExactClusterCAtom M cluster) :
    M.data.exactLayerClusterOfCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320CAtomEquiv hsingle atom.1) =
      definition57320ClusterEquiv hsingle cluster := by
  rcases (definition57_mem_exactClusterCAtoms_iff
    M cluster atom.1).mp atom.2 with
      ⟨edge, side, hedgeOwner, hincidence⟩
  have hatomOnLine :=
    M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hincidence
  have hlineOwner := M.data.exactLayerClusterOfLine_eq_clusterOfCAtom
    M.wellFormed M.data.layers.bounds.top
    (definition57320CAtomEquiv hsingle atom.1)
    (M.data.incidence.lineOfEdge edge) hatomOnLine
  have hline : M.data.exactLayerLineOfAtomOnLine M.wellFormed
        M.data.layers.bounds.top atom.1.1
        (definition57320CAtomEquiv hsingle atom.1).2
        (M.data.incidence.lineOfEdge edge) hatomOnLine =
      definition57320LineEquiv hsingle
        (M.data.incidence.lineOfEdge edge) := by
    apply Subtype.ext
    rfl
  calc
    M.data.exactLayerClusterOfCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320CAtomEquiv hsingle atom.1) =
        M.data.exactLayerClusterOfLine M.data.layers.bounds.top
          (M.data.exactLayerLineOfAtomOnLine M.wellFormed
            M.data.layers.bounds.top atom.1.1
            (definition57320CAtomEquiv hsingle atom.1).2
            (M.data.incidence.lineOfEdge edge) hatomOnLine) :=
      hlineOwner.symm
    _ = M.data.exactLayerClusterOfLine M.data.layers.bounds.top
          (definition57320LineEquiv hsingle
            (M.data.incidence.lineOfEdge edge)) := by rw [hline]
    _ = definition57320ClusterEquiv hsingle
          (definition57ExactClusterOfEdge M edge) :=
      (definition57320ClusterEquiv_clusterOfEdge hsingle edge).symm
    _ = definition57320ClusterEquiv hsingle cluster :=
      congrArg (definition57320ClusterEquiv hsingle) hedgeOwner

/-- The retained C-atom fibers of corresponding global and unique-layer
clusters are canonically equivalent. -/
def definition57320ExactClusterCAtomEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterCAtom M cluster ≃
      M.data.ExactLayerClusterCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) := by
  let toLayer : Definition57ExactClusterCAtom M cluster →
      M.data.ExactLayerClusterCAtom M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) :=
    fun atom => ⟨definition57320CAtomEquiv hsingle atom.1,
      definition57320_exactLayerClusterOfCAtom_eq
        hsingle cluster atom⟩
  apply Equiv.ofBijective toLayer
  constructor
  · intro first second heq
    apply Subtype.ext
    exact congrArg (fun atom => atom.1.1) heq
  · intro atom
    let pair := M.data.incidence.bottomPortPair
      M.wellFormed.atomsHaveTwoBottomPorts atom.1.1.1
    let edge := M.data.incidence.portEdge pair.first
    have hportAtom : M.data.incidence.portAtom pair.first =
        atom.1.1.1 :=
      (M.data.incidence.mem_bottomPortsAt atom.1.1.1 pair.first).mp
        pair.first_mem |>.1
    have hincidence : M.data.incidence.EdgeAtAtomOnSide
        atom.1.1.1 .bottom edge := by
      rw [M.data.incidence.edgeAtAtomOnSide_iff]
      exact ⟨pair.first, hportAtom, by
        exact (M.data.incidence.mem_bottomPortsAt
          atom.1.1.1 pair.first).mp pair.first_mem |>.2, rfl⟩
    have hatomOnLine :=
      M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hincidence
    have hlineOwner := M.data.exactLayerClusterOfLine_eq_clusterOfCAtom
      M.wellFormed M.data.layers.bounds.top atom.1
      (M.data.incidence.lineOfEdge edge) hatomOnLine
    have hline : M.data.exactLayerLineOfAtomOnLine M.wellFormed
          M.data.layers.bounds.top atom.1.1.1 atom.1.2
          (M.data.incidence.lineOfEdge edge) hatomOnLine =
        definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge edge) := by
      apply Subtype.ext
      rfl
    have hedgeOwner : definition57ExactClusterOfEdge M edge = cluster := by
      apply (definition57320ClusterEquiv hsingle).injective
      rw [definition57320ClusterEquiv_clusterOfEdge]
      rw [← hline]
      exact hlineOwner.trans atom.2
    let source : Definition57ExactClusterCAtom M cluster :=
      ⟨atom.1.1, (definition57_mem_exactClusterCAtoms_iff
        M cluster atom.1.1).mpr
          ⟨edge, .bottom, hedgeOwner, hincidence⟩⟩
    refine ⟨source, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The lower endpoint of a mapped global cluster bond has the mapped exact
layer-cluster owner. -/
theorem definition57320_layerBondLowerCluster_eq
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    M.data.exactLayerClusterOfCAtom M.wellFormed
        M.data.layers.bounds.top
        (M.data.layerCSkeletonBondLowerEndpoint M.wellFormed
          M.data.layers.bounds.top
          (definition57320CSkeletonBondEquiv hsingle bond.1)) =
      definition57320ClusterEquiv hsingle cluster := by
  let globalEndpoint :=
    definition57ExactClusterBondLowerEndpoint M cluster bond
  have howner := definition57320_exactLayerClusterOfCAtom_eq
    hsingle cluster globalEndpoint
  have hendpoint : M.data.layerCSkeletonBondLowerEndpoint M.wellFormed
        M.data.layers.bounds.top
        (definition57320CSkeletonBondEquiv hsingle bond.1) =
      definition57320CAtomEquiv hsingle globalEndpoint.1 := by
    apply Subtype.ext
    exact definition57320_layerBondLowerCAtom_eq_global
      hsingle bond.1
  rw [hendpoint]
  exact howner

/-- The literal retained-bond fibers of corresponding global and
unique-layer exact clusters are canonically equivalent. -/
def definition57320ExactClusterBondEquiv
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterBond M cluster ≃
      M.data.ExactLayerClusterBond M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) := by
  let toLayer : Definition57ExactClusterBond M cluster →
      M.data.ExactLayerClusterBond M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) :=
    fun bond => ⟨definition57320CSkeletonBondEquiv hsingle bond.1,
      definition57320_layerBondLowerCluster_eq hsingle cluster bond⟩
  apply Equiv.ofBijective toLayer
  constructor
  · intro first second heq
    apply Subtype.ext
    exact congrArg (fun bond => bond.1.1) heq
  · intro bond
    let globalBond : M.data.incidence.CSkeletonBond
        M.wellFormed.linePathWellFormed := bond.1.1
    let segment := M.data.incidence.orientedCSkeletonEdge
      M.wellFormed.linePathWellFormed globalBond.1
    let layerEndpoint := M.data.layerCSkeletonBondLowerEndpoint
      M.wellFormed M.data.layers.bounds.top bond.1
    have hincidence : M.data.incidence.EdgeAtAtomOnSide
        layerEndpoint.1.1 .top segment.firstEdge :=
      (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        (M.data.layerCSkeletonBondLowerCAtom_mem M.wellFormed
          M.data.layers.bounds.top bond.1)
    have hatomOnLine :=
      M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hincidence
    have hlineOwner := M.data.exactLayerClusterOfLine_eq_clusterOfCAtom
      M.wellFormed M.data.layers.bounds.top layerEndpoint
      (M.data.incidence.lineOfEdge segment.firstEdge) hatomOnLine
    have hline : M.data.exactLayerLineOfAtomOnLine M.wellFormed
          M.data.layers.bounds.top layerEndpoint.1.1 layerEndpoint.2
          (M.data.incidence.lineOfEdge segment.firstEdge) hatomOnLine =
        definition57320LineEquiv hsingle
          (M.data.incidence.lineOfEdge segment.firstEdge) := by
      apply Subtype.ext
      rfl
    have hedgeOwner : definition57ExactClusterOfEdge M segment.firstEdge =
        cluster := by
      apply (definition57320ClusterEquiv hsingle).injective
      rw [definition57320ClusterEquiv_clusterOfEdge]
      rw [← hline]
      exact hlineOwner.trans bond.2
    let source : Definition57ExactClusterBond M cluster :=
      ⟨globalBond, hedgeOwner⟩
    refine ⟨source, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The global and exact unique-layer retained-bond multigraphs of a
corresponding cluster are canonically isomorphic. -/
def definition57320ExactClusterBondMultigraphIso
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph M cluster)
      (M.data.exactLayerClusterBondMultigraph M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster)) where
  vertexEquiv := definition57320ExactClusterCAtomEquiv hsingle cluster
  edgeEquiv := definition57320ExactClusterBondEquiv hsingle cluster
  endpoints_map := by
    intro bond
    have hlower :
        (⟨M.data.layerCSkeletonBondLowerEndpoint M.wellFormed
            M.data.layers.bounds.top
            (definition57320CSkeletonBondEquiv hsingle bond.1),
          definition57320_layerBondLowerCluster_eq
            hsingle cluster bond⟩ :
          M.data.ExactLayerClusterCAtom M.wellFormed
            M.data.layers.bounds.top
            (definition57320ClusterEquiv hsingle cluster)) =
        definition57320ExactClusterCAtomEquiv hsingle cluster
          (definition57ExactClusterBondLowerEndpoint M cluster bond) := by
      apply Subtype.ext
      apply Subtype.ext
      exact definition57320_layerBondLowerCAtom_eq_global
        hsingle bond.1
    have hglobalUpper :
        (definition57ExactClusterBondUpperEndpoint M cluster bond).1 =
          definition57ExactBondUpperCAtom
            M.wellFormed.linePathWellFormed bond.1 := rfl
    have hupper :
        (⟨M.data.layerCSkeletonBondUpperEndpoint M.wellFormed
            M.data.layers.bounds.top
            (definition57320CSkeletonBondEquiv hsingle bond.1),
          (M.data.exactLayerClusterOfCAtom_lower_eq_upper M.wellFormed
            M.data.layers.bounds.top
            (definition57320CSkeletonBondEquiv hsingle bond.1)).symm.trans
              (definition57320_layerBondLowerCluster_eq
                hsingle cluster bond)⟩ :
          M.data.ExactLayerClusterCAtom M.wellFormed
            M.data.layers.bounds.top
            (definition57320ClusterEquiv hsingle cluster)) =
        definition57320ExactClusterCAtomEquiv hsingle cluster
          (definition57ExactClusterBondUpperEndpoint M cluster bond) := by
      apply Subtype.ext
      apply Subtype.ext
      exact definition57320_layerBondUpperCAtom_eq_global
        hsingle bond.1
    change Sym2.mk
        (⟨M.data.layerCSkeletonBondLowerEndpoint M.wellFormed
            M.data.layers.bounds.top
            (definition57320CSkeletonBondEquiv hsingle bond.1), _⟩ :
          M.data.ExactLayerClusterCAtom M.wellFormed
            M.data.layers.bounds.top
            (definition57320ClusterEquiv hsingle cluster))
        (⟨M.data.layerCSkeletonBondUpperEndpoint M.wellFormed
            M.data.layers.bounds.top
            (definition57320CSkeletonBondEquiv hsingle bond.1), _⟩ :
          M.data.ExactLayerClusterCAtom M.wellFormed
            M.data.layers.bounds.top
            (definition57320ClusterEquiv hsingle cluster)) =
      Sym2.mk
        (definition57320ExactClusterCAtomEquiv hsingle cluster
          (definition57ExactClusterBondLowerEndpoint M cluster bond))
        (definition57320ExactClusterCAtomEquiv hsingle cluster
          (definition57ExactClusterBondUpperEndpoint M cluster bond))
    rw [hlower, hupper]

/-- Corresponding global and exact unique-layer clusters have equal
recollision number. -/
theorem definition57320ClusterRecollisionNumber_map
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      M.data.exactLayerClusterRecollisionNumber M.wellFormed
        M.data.layers.bounds.top
        (definition57320ClusterEquiv hsingle cluster) := by
  exact (definition57320ExactClusterBondMultigraphIso
    hsingle cluster).circuitRank_eq

/-! ### Exact comparison with Definition 3.20(1b) -/

/-- Requiring every complete component to contain a root line is equivalent
to the linewise half of Definition 3.20(1b) in one physical layer. -/
theorem definition57320_componentsContainRoot_iff_clauseB_lines
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    (∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component) ↔
      ∀ line ∈ M.data.layers.linesOccurringAt
          M.data.layers.bounds.top,
        (∃ rootLine ∈ M.data.layers.linesCrossingAt
            M.data.layers.bounds.top,
          M.data.incidence.LinesConnectedVia
            (M.data.layers.atomsAt M.data.layers.bounds.top)
            line rootLine) ∨
          line ∈ M.data.layers.linesCrossingAt
            M.data.layers.bounds.top := by
  constructor
  · intro hcomponents line _hlineOccurs
    rcases hcomponents (definition57ExactComponentOfLine M line) with
      ⟨rootLine, hroot, hrootComponent⟩
    have hrootCrosses : rootLine ∈
        M.data.layers.linesCrossingAt M.data.layers.bounds.top := by
      rw [M.data.layers.linesCrossingAt_top_eq_rootLines,
        M.data.layers.mem_rootLines]
      exact hroot
    rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
      hsingle line rootLine).mp hrootComponent.symm with
        hlineEq | hconnected
    · subst rootLine
      exact Or.inr hrootCrosses
    · exact Or.inl ⟨rootLine, hrootCrosses, hconnected⟩
  · intro hlines component
    refine Quotient.inductionOn component ?_
    intro edge
    let line := M.data.incidence.lineOfEdge edge
    have hlineOccurs : line ∈ M.data.layers.linesOccurringAt
        M.data.layers.bounds.top :=
      definition57320_line_mem_top hsingle line
    have hedgeComponent : M.data.incidence.moleculeComponentOfEdge edge =
        definition57ExactComponentOfLine M line :=
      M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        M.wellFormed.linePathWellFormed line edge rfl
    rcases hlines line hlineOccurs with
      ⟨rootLine, hrootCrosses, hconnected⟩ | hlineCrosses
    · have hroot : M.data.layers.IsRootLine rootLine := by
        rw [← M.data.layers.mem_rootLines,
          ← M.data.layers.linesCrossingAt_top_eq_rootLines]
        exact hrootCrosses
      have hlineRootComponent : definition57ExactComponentOfLine M line =
          definition57ExactComponentOfLine M rootLine :=
        definition57320_componentOfLine_eq_of_linesConnectedVia M
          (M.data.layers.atomsAt M.data.layers.bounds.top) hconnected
      exact ⟨rootLine, hroot,
        hlineRootComponent.symm.trans hedgeComponent.symm⟩
    · have hroot : M.data.layers.IsRootLine line := by
        rw [← M.data.layers.mem_rootLines,
          ← M.data.layers.linesCrossingAt_top_eq_rootLines]
        exact hlineCrosses
      exact ⟨line, hroot, hedgeComponent.symm⟩

/-- The linewise half of Definition 3.20(1b) implies its atom-component
half in one physical layer. -/
theorem definition57320_clauseB_components_of_lines
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (hlines : ∀ line ∈ M.data.layers.linesOccurringAt
        M.data.layers.bounds.top,
      (∃ rootLine ∈ M.data.layers.linesCrossingAt
          M.data.layers.bounds.top,
        M.data.incidence.LinesConnectedVia
          (M.data.layers.atomsAt M.data.layers.bounds.top)
          line rootLine) ∨
        line ∈ M.data.layers.linesCrossingAt
          M.data.layers.bounds.top) :
    ∀ component : M.data.LayerComponent M.data.layers.bounds.top,
      ∃ rootLine ∈ M.data.layers.linesCrossingAt
          M.data.layers.bounds.top,
        M.data.LineMeetsLayerComponent M.data.layers.bounds.top
          component rootLine := by
  intro component
  refine Quotient.inductionOn component ?_
  intro anchor
  let edge := definition57320EdgeOfAtom M anchor.1
  let line := M.data.incidence.lineOfEdge edge
  have hanchorLine : M.data.incidence.AtomOnLine anchor.1 line :=
    M.data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide
      (definition57320_edgeOfAtom_incident M anchor.1)
  have hlineOccurs : line ∈ M.data.layers.linesOccurringAt
      M.data.layers.bounds.top :=
    definition57320_line_mem_top hsingle line
  rcases hlines line hlineOccurs with
    ⟨rootLine, hrootCrosses, hconnected⟩ | hlineCrosses
  · rcases hconnected with
      ⟨lineAtom, rootAtom, hlineAtomMem, hrootAtomMem,
        hlineAtomLine, hrootAtomLine, hsame⟩
    have hanchorLineAtom : M.data.incidence.SameBondComponentWithin
        (M.data.layers.atomsAt M.data.layers.bounds.top)
        anchor ⟨lineAtom, hlineAtomMem⟩ := by
      have hsameLine :=
        definition57320_sameBondComponentWithin_atomFinset_of_atomOnLine
          M line hanchorLine hlineAtomLine
      let atomEquiv : M.data.incidence.AtomIn
            (M.data.layers.atomsAt M.data.layers.bounds.top) ≃
          M.data.incidence.AtomIn M.data.incidence.atomFinset :=
        Equiv.subtypeEquiv (Equiv.refl _) fun atom => by
          simp [definition57320_atomsAt_top_eq_atomFinset hsingle]
      have pullSame : ∀ {first second :
          M.data.incidence.AtomIn M.data.incidence.atomFinset},
          M.data.incidence.SameBondComponentWithin
              M.data.incidence.atomFinset first second →
            M.data.incidence.SameBondComponentWithin
              (M.data.layers.atomsAt M.data.layers.bounds.top)
              (atomEquiv.symm first) (atomEquiv.symm second) := by
        intro first second hsameAtoms
        induction hsameAtoms with
        | rel first second hadjacent =>
            exact Relation.EqvGen.rel _ _ (by
              simpa [atomEquiv] using hadjacent)
        | refl atom => exact Relation.EqvGen.refl _
        | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans first second third _ _ ih₁ ih₂ =>
            exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      simpa [atomEquiv] using pullSame hsameLine
    have hanchorRoot : M.data.incidence.SameBondComponentWithin
        (M.data.layers.atomsAt M.data.layers.bounds.top)
        anchor ⟨rootAtom, hrootAtomMem⟩ :=
      Relation.EqvGen.trans _ _ _ hanchorLineAtom hsame
    refine ⟨rootLine, hrootCrosses, rootAtom, ?_, hrootAtomLine⟩
    refine ⟨hrootAtomMem, ?_⟩
    exact (M.data.incidence.bondComponentMk_eq_iff
      (M.data.layers.atomsAt M.data.layers.bounds.top)
      ⟨rootAtom, hrootAtomMem⟩ anchor).mpr hanchorRoot.symm
  · refine ⟨line, hlineCrosses, anchor.1, ?_, hanchorLine⟩
    exact ⟨anchor.2, rfl⟩

/-- Definition 5.7's exact component-root condition is exactly Definition
3.20(1b) for a molecule with one physical layer. -/
theorem definition57320ComponentsContainRoot_iff_clauseB
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    (∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component) ↔
      M.data.Definition320ClauseBAt M.wellFormed
        M.data.layers.bounds.top := by
  unfold MoleculeData.Definition320ClauseBAt
  constructor
  · intro hcomponents
    have hlines :=
      (definition57320_componentsContainRoot_iff_clauseB_lines
        hsingle).mp hcomponents
    exact ⟨hlines,
      definition57320_clauseB_components_of_lines hsingle hlines⟩
  · intro hclause
    exact (definition57320_componentsContainRoot_iff_clauseB_lines
      hsingle).mpr hclause.1

/-- A generic extensional bridge between two exact one-layer carrier
systems for a fixed labeled molecule.

The three numerical fields state preservation on the displayed carrier
equivalences.  The final two fields transport the two structural clauses
whose formulations do not reduce to cardinality: component coverage by a
root and the literal O-atom multigraph forest. -/
structure Definition57320ExactOneLayerCarrierBridge
    (M : LabeledMolecule) where
  clusterEquiv : Definition57ExactCluster M ≃
    M.data.ExactLayerCluster M.data.layers.bounds.top
  componentEquiv : Definition57ExactComponent M ≃
    M.data.ExactLayerComponent M.data.layers.bounds.top
  clusterParticleNumber_map : ∀ cluster,
    definition57ExactClusterParticleNumber M cluster =
      M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top
        (clusterEquiv cluster)
  clusterRecollisionNumber_map : ∀ cluster,
    definition57ExactClusterRecollisionNumber M cluster =
      M.data.exactLayerClusterRecollisionNumber M.wellFormed
        M.data.layers.bounds.top (clusterEquiv cluster)
  componentClusterNumber_map : ∀ component,
    definition57ExactComponentClusterNumber M component =
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top
        (componentEquiv component)
  componentsContainRoot_iff_clauseB :
    (∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component) ↔
      M.data.Definition320ClauseBAt M.wellFormed
        M.data.layers.bounds.top
  clusterGraphForest_iff :
    Definition57ExactClusterGraphIsForest M ↔
      M.data.ExactLayerClusterGraphIsForest M.wellFormed
        M.data.layers.bounds.top

/-- Assemble the generic transport interface entirely from the canonical
one-layer constructions. -/
def definition57320CanonicalCarrierBridge
    {ell : ℕ} {M : LabeledMolecule}
    (hsingle : Definition57IsSingleLayerAt ell M) :
    Definition57320ExactOneLayerCarrierBridge M where
  clusterEquiv := definition57320ClusterEquiv hsingle
  componentEquiv := definition57320ComponentEquiv hsingle
  clusterParticleNumber_map :=
    definition57320ClusterParticleNumber_map hsingle
  clusterRecollisionNumber_map :=
    definition57320ClusterRecollisionNumber_map hsingle
  componentClusterNumber_map :=
    definition57320ComponentClusterNumber_map hsingle
  componentsContainRoot_iff_clauseB :=
    definition57320ComponentsContainRoot_iff_clauseB hsingle
  clusterGraphForest_iff := definition57320ClusterGraphForest_iff hsingle

namespace Definition57320ExactOneLayerCarrierBridge

/-- Transport the strict component cluster cap from Definition 5.7 to
Definition 3.20. -/
theorem componentCap_to_definition320
    {M : LabeledMolecule}
    (bridge : Definition57320ExactOneLayerCarrierBridge M)
    {Lambda : ℕ}
    (hcap : ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < Lambda) :
    ∀ component : M.data.ExactLayerComponent M.data.layers.bounds.top,
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top
        component < Lambda := by
  intro component
  let source := bridge.componentEquiv.symm component
  have hsource := hcap source
  rw [bridge.componentClusterNumber_map source] at hsource
  simpa [source] using hsource

/-- Pull the strict component cluster cap back to Definition 5.7. -/
theorem componentCap_from_definition320
    {M : LabeledMolecule}
    (bridge : Definition57320ExactOneLayerCarrierBridge M)
    {Lambda : ℕ}
    (hcap : ∀ component :
        M.data.ExactLayerComponent M.data.layers.bounds.top,
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top
        component < Lambda) :
    ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < Lambda := by
  intro component
  rw [bridge.componentClusterNumber_map component]
  exact hcap (bridge.componentEquiv component)

/-- Transport both per-cluster bounds from Definition 5.7 to Definition
3.20. -/
theorem clusterBounds_to_definition320
    {M : LabeledMolecule}
    (bridge : Definition57320ExactOneLayerCarrierBridge M)
    {Lambda Gamma : ℕ}
    (hbounds : ∀ cluster : Definition57ExactCluster M,
      definition57ExactClusterParticleNumber M cluster ≤ Lambda ∧
        definition57ExactClusterRecollisionNumber M cluster ≤
          (Gamma : ℤ)) :
    ∀ cluster : M.data.ExactLayerCluster M.data.layers.bounds.top,
      M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top
          cluster ≤ Lambda ∧
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster ≤ (Gamma : ℤ) := by
  intro cluster
  let source := bridge.clusterEquiv.symm cluster
  have hsource := hbounds source
  rw [bridge.clusterParticleNumber_map source,
    bridge.clusterRecollisionNumber_map source] at hsource
  simpa [source] using hsource

/-- Pull both per-cluster bounds back to Definition 5.7. -/
theorem clusterBounds_from_definition320
    {M : LabeledMolecule}
    (bridge : Definition57320ExactOneLayerCarrierBridge M)
    {Lambda Gamma : ℕ}
    (hbounds : ∀ cluster :
        M.data.ExactLayerCluster M.data.layers.bounds.top,
      M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top
          cluster ≤ Lambda ∧
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster ≤ (Gamma : ℤ)) :
    ∀ cluster : Definition57ExactCluster M,
      definition57ExactClusterParticleNumber M cluster ≤ Lambda ∧
        definition57ExactClusterRecollisionNumber M cluster ≤
          (Gamma : ℤ) := by
  intro cluster
  rw [bridge.clusterParticleNumber_map cluster,
    bridge.clusterRecollisionNumber_map cluster]
  exact hbounds (bridge.clusterEquiv cluster)

end Definition57320ExactOneLayerCarrierBridge

/-! ## Representative equivalence -/

/-- Conditional exact form of Definition 5.11's assertion that the
`s = 1` instance of Definition 5.7 is Definition 3.20's set
`T_{Lambda_ell}`.

The hypotheses expose precisely what is not definitional: numerical
parameter agreement, extensional transport between the two exact quotient
carriers, and the missing no-initial-link condition. -/
theorem definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement :
      Definition57320ExactTParameterAgreement parameters ell earlier)
    (M : LabeledMolecule)
    (bridge : Definition57320ExactOneLayerCarrierBridge M)
    (noInitialLinks : M.data.incidence.linkCount = 0) :
    Definition57ExactIsFRepresentative parameters ell 1 M ↔
      MoleculeData.ExactIsTRepresentative earlier M := by
  constructor
  · intro hF
    rcases hF with
      ⟨⟨hellPositive, hsingle, hrootLabels, hcomponentsRoot,
        hclusterBounds, hclusterForest⟩, hcomponentCap⟩
    have hroot : MoleculeData.HasUniqueRootLabeledOne M :=
      (definition57RootLabelsAreInitialSegment_one_iff M).mp hrootLabels
    refine ⟨?_, ?_, noInitialLinks, hroot, ?_, ?_, ?_, ?_⟩
    · exact hsingle.1.trans agreement.layer_eq.symm
    · exact hsingle.2.trans agreement.layer_eq.symm
    · refine ⟨definition57320_oneRoot_crossingCard_le M earlier hroot,
        ?_, ?_⟩
      · intro component
        have hcap := bridge.componentCap_to_definition320 hcomponentCap
          component
        simpa [agreement.clusterCap_eq] using hcap
      · intro cluster
        have hbounds := bridge.clusterBounds_to_definition320 hclusterBounds
          cluster
        simpa [agreement.clusterCap_eq, agreement.recollisionCap_eq] using
          hbounds
    · exact bridge.componentsContainRoot_iff_clauseB.mp hcomponentsRoot
    · exact bridge.clusterGraphForest_iff.mp hclusterForest
    · exact bottomInitialLinkGraphIsForest_of_linkCount_eq_zero
        M noInitialLinks
  · intro hT
    rcases hT with
      ⟨hlow, hhigh, _hlinks, hroot, hclauseA, hclauseB,
        hclusterForest, _hbottomForest⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact agreement.layer_eq ▸ earlier.ell_positive
    · exact ⟨hlow.trans agreement.layer_eq,
        hhigh.trans agreement.layer_eq⟩
    · exact (definition57RootLabelsAreInitialSegment_one_iff M).mpr hroot
    · exact bridge.componentsContainRoot_iff_clauseB.mpr hclauseB
    · apply bridge.clusterBounds_from_definition320
      intro cluster
      have hbounds := hclauseA.2.2 cluster
      simpa [agreement.clusterCap_eq, agreement.recollisionCap_eq] using
        hbounds
    · exact bridge.clusterGraphForest_iff.mpr hclusterForest
    · apply bridge.componentCap_from_definition320
      intro component
      have hcap := hclauseA.2.1 component
      simpa [agreement.clusterCap_eq] using hcap

/-- Canonical specialization of the representative equivalence.  On either
side the single-layer predicate supplies the canonical carrier bridge, so
every numerical and graph clause is transported by a theorem above; only
the literal no-initial-link condition remains an input. -/
theorem definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement :
      Definition57320ExactTParameterAgreement parameters ell earlier)
    (M : LabeledMolecule)
    (noInitialLinks : M.data.incidence.linkCount = 0) :
    Definition57ExactIsFRepresentative parameters ell 1 M ↔
      MoleculeData.ExactIsTRepresentative earlier M := by
  constructor
  · intro hF
    let hsingle := hF.1.2.1
    exact (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative
      parameters ell earlier agreement M
        (definition57320CanonicalCarrierBridge hsingle)
        noInitialLinks).mp hF
  · intro hT
    have hsingle : Definition57IsSingleLayerAt ell M :=
      ⟨hT.1.trans agreement.layer_eq,
        hT.2.1.trans agreement.layer_eq⟩
    exact (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative
      parameters ell earlier agreement M
        (definition57320CanonicalCarrierBridge hsingle)
        noInitialLinks).mpr hT

/-- Literal comparison with the missing Definition-3.20 condition exposed
inside the proposition: corrected `T_Lambda_ell` is the one-root
Definition-5.7 class intersected with the no-initial-link locus. -/
theorem definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement :
      Definition57320ExactTParameterAgreement parameters ell earlier)
    (M : LabeledMolecule) :
    (Definition57ExactIsFRepresentative parameters ell 1 M ∧
        M.data.incidence.linkCount = 0) ↔
      MoleculeData.ExactIsTRepresentative earlier M := by
  constructor
  · rintro ⟨hF, hlinks⟩
    exact (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
      parameters ell earlier agreement M hlinks).mp hF
  · intro hT
    have hF :=
      (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
        parameters ell earlier agreement M hT.2.2.1).mpr hT
    exact ⟨hF, hT.2.2.1⟩

/-! ## Uniform representative and quotient compatibility -/

/-- Uniform data sufficient for the Definition-5.11 identification.  After
the canonical theorems above, the only semantic implication not stated by
Definition 5.7 is absence of initial links. -/
structure Definition57320ExactTCompatibility
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters) where
  parameterAgreement :
    Definition57320ExactTParameterAgreement parameters ell earlier
  noInitialLinks_of_definition57 : ∀ M : LabeledMolecule,
    Definition57ExactIsFRepresentative parameters ell 1 M →
      M.data.incidence.linkCount = 0

/-- Uniform representative-level equivalence under the explicit exact
compatibility data. -/
theorem Definition57320ExactTCompatibility.representative_iff
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (compatibility :
      Definition57320ExactTCompatibility parameters ell earlier)
    (M : LabeledMolecule) :
    Definition57ExactIsFRepresentative parameters ell 1 M ↔
      MoleculeData.ExactIsTRepresentative earlier M := by
  constructor
  · intro hF
    exact (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
      parameters ell earlier compatibility.parameterAgreement M
      (compatibility.noInitialLinks_of_definition57 M hF)).mp hF
  · intro hT
    exact (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
      parameters ell earlier compatibility.parameterAgreement M
      hT.2.2.1).mpr hT

/-- Under uniform exact compatibility, Definition 5.11's one-root quotient
is canonically equivalent to the corrected Definition-3.20 `T` quotient. -/
noncomputable def definition511TEquivExactDefinition320T
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (compatibility :
      Definition57320ExactTCompatibility parameters ell earlier) :
    Definition511T parameters ell ≃ ExactDefinition320T earlier := by
  let representativeEquiv :
      Definition57ExactF parameters ell 1 ≃
        {M : LabeledMolecule //
          MoleculeData.ExactIsTRepresentative earlier M} :=
    {
      toFun := fun M =>
        ⟨M.1, (compatibility.representative_iff M).mp M.2⟩
      invFun := fun M =>
        ⟨M.1, (compatibility.representative_iff M).mpr M.2⟩
      left_inv := fun M => Subtype.ext rfl
      right_inv := fun M => Subtype.ext rfl
    }
  exact Quotient.congr representativeEquiv (fun first second => Iff.rfl)

end

end Boltzmann.HardSphere
