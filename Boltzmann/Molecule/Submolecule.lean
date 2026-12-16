module

public import Boltzmann.Molecule.CMoleculeReduction

/-!
# Certified induced sub-molecules

This file formalizes the printed core of paper Definition 8.1(3).  A
sub-molecule is selected by a finite subset of the ambient atom carrier.  The
incidences at those atoms are retained, internal bonds remain bonds, and a
bond crossing from the selected subset to its complement becomes a free
nonempty end at its retained incidence.

Definition 8.1(3) does not say which ambient empty particle lines belong to
an atom subset: an empty end has no atom from which membership could be
deduced.  It also prints no rule for initial links, layer bounds, or the
lifespan of a line fragment.  The core realization therefore classifies
exactly the target edges and lines that have an atomic incidence and leaves
empty lines and all layer/link completion data visible in the target's
independent well-formed molecule structure.  In particular, it neither
excludes nor silently allocates empty particle lines.

Selecting atoms can split one ambient particle line into several target
particle lines.  Therefore the certified relation below maps each nonempty
target line fragment to its ambient owner, rather than imposing an incorrect
equivalence of line carriers.  Exact port transport and preservation and
reflection of local seriality prevent either changing sides or reconnecting
fragments across different ambient lines.  No equality of ambient and target
layer bounds is asserted: in the Definition 3.17 application the target is a
time-prefix reduction and can have strictly fewer layers than the prescribed
ambient molecule.

The relation is carrier-explicit and intentionally partial: it specifies the
complete atom-incidence result and requires target well-formedness, but does
not choose canonical `Fin` names for the induced finite carriers or construct
the split particle-line paths.  Empty-line allocation and layer/link
compatibility are separate construction obligations rather than unprinted
consequences of Definition 8.1(3).
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## Source-determined retained carriers and edge forms -/

/-- Definition 8.1(3)'s atom-level identity of a sub-molecule of `data`.

Elements are literal ambient atom identities, so membership itself expresses
the printed inclusion `M' \subseteq M`. -/
abbrev AtomSubmolecule (data : MoleculeData) :=
  Finset data.incidence.Atom

/-- An atom-submolecule is literally contained in the ambient atom carrier. -/
theorem atomSubmolecule_subset_ambient (data : MoleculeData)
    (submolecule : AtomSubmolecule data) :
    submolecule ⊆ data.incidence.atomFinset := by
  intro atom _
  simp [RawIncidence.atomFinset]

/-- An ambient edge has an incidence at a retained atom. -/
def EdgeMeetsAtomSubmolecule (data : MoleculeData)
    (submolecule : AtomSubmolecule data)
    (edge : data.incidence.Edge) : Prop :=
  ∃ port : data.incidence.Port,
    data.incidence.portEdge port = edge ∧
      data.incidence.portAtom port ∈ submolecule

/-- An ambient bond is internal when all of its atomic incidences are at
retained atoms. -/
def BondInternalToAtomSubmolecule (data : MoleculeData)
    (submolecule : AtomSubmolecule data)
    (edge : data.incidence.Edge) : Prop :=
  data.incidence.edgeForm edge = .bond ∧
    ∀ port ∈ data.incidence.portsOfEdge edge,
      data.incidence.portAtom port ∈ submolecule

/-- A crossing bond has a retained endpoint incidence and an omitted endpoint
incidence.  Multiplicity remains explicit through the two port witnesses. -/
def BondCrossesAtomSubmolecule (data : MoleculeData)
    (submolecule : AtomSubmolecule data)
    (edge : data.incidence.Edge) : Prop :=
  data.incidence.edgeForm edge = .bond ∧
    (∃ retainedPort ∈ data.incidence.portsOfEdge edge,
      data.incidence.portAtom retainedPort ∈ submolecule) ∧
    (∃ omittedPort ∈ data.incidence.portsOfEdge edge,
      data.incidence.portAtom omittedPort ∉ submolecule)

/-- Definition 8.1(3)'s exact induced form of an ambient edge that survives.

Internal bonds remain bonds.  A crossing bond becomes a free nonempty end.
An already existing non-bond edge meeting the selected atom set retains its
form, including its free/fixed status. -/
inductive AtomSubmoleculeInducedEdgeForm (data : MoleculeData)
    (submolecule : AtomSubmolecule data) (edge : data.incidence.Edge) :
    EdgeForm → Prop
  | internalBond
      (h : BondInternalToAtomSubmolecule data submolecule edge) :
      AtomSubmoleculeInducedEdgeForm data submolecule edge .bond
  | crossingBond
      (h : BondCrossesAtomSubmolecule data submolecule edge) :
      AtomSubmoleculeInducedEdgeForm data submolecule edge
        (.nonemptyEnd .free)
  | inheritedEnd
      (hForm : data.incidence.edgeForm edge ≠ .bond)
      (hMeets : EdgeMeetsAtomSubmolecule data submolecule edge) :
      AtomSubmoleculeInducedEdgeForm data submolecule edge
        (data.incidence.edgeForm edge)

/-- The crossing-bond clause has exactly the free-end form printed in
Definition 8.1(3). -/
theorem crossingBond_inducedEdgeForm_free (data : MoleculeData)
    (submolecule : AtomSubmolecule data) (edge : data.incidence.Edge)
    (h : BondCrossesAtomSubmolecule data submolecule edge) :
    AtomSubmoleculeInducedEdgeForm data submolecule edge
      (.nonemptyEnd .free) :=
  .crossingBond h

/-- The induced edge form is functional.  In particular, the internal and
crossing bond cases cannot overlap. -/
theorem AtomSubmoleculeInducedEdgeForm.unique
    {data : MoleculeData} {submolecule : AtomSubmolecule data}
    {edge : data.incidence.Edge} {first second : EdgeForm}
    (hFirst : AtomSubmoleculeInducedEdgeForm data submolecule edge first)
    (hSecond : AtomSubmoleculeInducedEdgeForm data submolecule edge second) :
    first = second := by
  cases hFirst with
  | internalBond hInternal =>
      cases hSecond with
      | internalBond => rfl
      | crossingBond hCrossing =>
          rcases hCrossing.2.2 with ⟨port, hPort, hOmitted⟩
          exact False.elim (hOmitted (hInternal.2 port hPort))
      | inheritedEnd hNotBond _ =>
          exact False.elim (hNotBond hInternal.1)
  | crossingBond hCrossing =>
      cases hSecond with
      | internalBond hInternal =>
          rcases hCrossing.2.2 with ⟨port, hPort, hOmitted⟩
          exact False.elim (hOmitted (hInternal.2 port hPort))
      | crossingBond => rfl
      | inheritedEnd hNotBond _ =>
          exact False.elim (hNotBond hCrossing.1)
  | inheritedEnd hNotBond _ =>
      cases hSecond with
      | internalBond hInternal =>
          exact False.elim (hNotBond hInternal.1)
      | crossingBond hCrossing =>
          exact False.elim (hNotBond hCrossing.1)
      | inheritedEnd => rfl

/-- Every edge meeting the selected atom set has one and only one induced
atom-incidence form.  This proves that the
three cases above are exhaustive without making any decision about ambient
or target empty particle lines. -/
theorem atomSubmoleculeInducedEdgeForm_existsUnique
    {data : MoleculeData} (submolecule : AtomSubmolecule data)
    (edge : data.incidence.Edge)
    (hMeets : EdgeMeetsAtomSubmolecule data submolecule edge) :
    ∃! form : EdgeForm,
      AtomSubmoleculeInducedEdgeForm data submolecule edge form := by
  classical
  by_cases hBond : data.incidence.edgeForm edge = .bond
  · by_cases hInternal : ∀ port ∈ data.incidence.portsOfEdge edge,
        data.incidence.portAtom port ∈ submolecule
    · refine ⟨.bond, .internalBond ⟨hBond, hInternal⟩, ?_⟩
      intro candidate hCandidate
      exact hCandidate.unique (.internalBond ⟨hBond, hInternal⟩)
    · push Not at hInternal
      rcases hInternal with ⟨omittedPort, hOmittedEdge, hOmitted⟩
      rcases hMeets with ⟨retainedPort, hRetainedEdge, hRetained⟩
      have hRetainedMem :
          retainedPort ∈ data.incidence.portsOfEdge edge := by
        simpa using hRetainedEdge
      refine ⟨.nonemptyEnd .free,
        .crossingBond ⟨hBond,
          ⟨retainedPort, hRetainedMem, hRetained⟩,
          ⟨omittedPort, hOmittedEdge, hOmitted⟩⟩, ?_⟩
      intro candidate hCandidate
      exact hCandidate.unique (.crossingBond ⟨hBond,
        ⟨retainedPort, hRetainedMem, hRetained⟩,
        ⟨omittedPort, hOmittedEdge, hOmitted⟩⟩)
  · refine ⟨data.incidence.edgeForm edge,
      .inheritedEnd hBond hMeets, ?_⟩
    intro candidate hCandidate
    exact hCandidate.unique (.inheritedEnd hBond hMeets)

/-- A well-formed ambient empty end cannot meet an atom subset.  This is why
Definition 8.1(3)'s atom subset cannot determine the allocation of empty
particle lines. -/
theorem emptyEnd_not_edgeMeetsAtomSubmolecule
    {data : MoleculeData} (hWellFormed : data.WellFormed)
    (submolecule : AtomSubmolecule data) (edge : data.incidence.Edge)
    (hEmpty : data.incidence.edgeForm edge = .emptyEnd) :
    ¬ EdgeMeetsAtomSubmolecule data submolecule edge := by
  intro hMeets
  rcases hMeets with ⟨port, hPortEdge, _⟩
  have hNoPorts := data.incidence.portsOfEdge_eq_empty_of_emptyEnd
    hWellFormed.emptyEndsHaveNoPorts hEmpty
  have hPort : port ∈ data.incidence.portsOfEdge edge := by
    simpa using hPortEdge
  rw [hNoPorts] at hPort
  simp at hPort

/-- The literal selected atom carrier. -/
abbrev RetainedSubmoleculeAtom (data : MoleculeData)
    (submolecule : AtomSubmolecule data) :=
  {atom : data.incidence.Atom // atom ∈ submolecule}

/-- Exactly the ambient edge identities incident to at least one selected
atom.  Empty ends have no incidence and therefore do not belong here. -/
abbrev RetainedSubmoleculeEdge (data : MoleculeData)
    (submolecule : AtomSubmolecule data) :=
  {edge : data.incidence.Edge //
    EdgeMeetsAtomSubmolecule data submolecule edge}

/-- Exactly the ambient ports based at selected atoms. -/
abbrev RetainedSubmoleculePort (data : MoleculeData)
    (submolecule : AtomSubmolecule data) :=
  {port : data.incidence.Port //
    data.incidence.portAtom port ∈ submolecule}

/-- The retained edge containing a retained port. -/
def RetainedSubmoleculePort.edge {data : MoleculeData}
    {submolecule : AtomSubmolecule data}
    (port : RetainedSubmoleculePort data submolecule) :
    RetainedSubmoleculeEdge data submolecule :=
  ⟨data.incidence.portEdge port.1,
    ⟨port.1, rfl, port.2⟩⟩

/-- The retained atom underlying a retained port. -/
def RetainedSubmoleculePort.atom {data : MoleculeData}
    {submolecule : AtomSubmolecule data}
    (port : RetainedSubmoleculePort data submolecule) :
    RetainedSubmoleculeAtom data submolecule :=
  ⟨data.incidence.portAtom port.1, port.2⟩

/-- Target edges having an atomic incidence.  Empty ends are deliberately
outside this carrier, so Definition 8.1(3)'s silence about empty particle
lines is represented rather than resolved by convention. -/
abbrev AtomIncidentTargetEdge (target : MoleculeData) :=
  {edge : target.incidence.Edge //
    ∃ port : target.incidence.Port,
      target.incidence.portEdge port = edge}

/-- Target particle-line fragments having at least one atom-incident edge.
Empty particle lines are deliberately outside this carrier. -/
abbrev AtomIncidentTargetLine (target : MoleculeData) :=
  {line : target.incidence.Line //
    ∃ edge : AtomIncidentTargetEdge target,
      target.incidence.lineOfEdge edge.1 = line}

namespace AtomIncidentTargetEdge

/-- The nonempty target line fragment containing an atom-incident edge. -/
def line {target : MoleculeData} (edge : AtomIncidentTargetEdge target) :
    AtomIncidentTargetLine target :=
  ⟨target.incidence.lineOfEdge edge.1, ⟨edge, rfl⟩⟩

end AtomIncidentTargetEdge

/-! ## Complete certified realization -/

/-- Complete carrier-explicit evidence for the atom-incidence core of the
Definition 8.1(3) sub-molecule on `submolecule`.

The equivalences give exact completeness and soundness for selected atoms,
all ports based there, and all edges with such a port.  Particle lines may
split, so each nonempty target fragment maps to its ambient owner.  The
seriality biconditional rules out both artificial reconnection and artificial
splitting at a retained atom.

Target empty edges and lines, initial links, and all target layer data remain
outside this certificate because the printed definition does not determine
them from the atom subset. -/
structure AtomSubmoleculeRealization (ambient target : MoleculeData)
    (submolecule : AtomSubmolecule ambient) where
  ambientWellFormed : ambient.WellFormed
  targetWellFormed : target.WellFormed
  atomEquiv :
    RetainedSubmoleculeAtom ambient submolecule ≃ target.incidence.Atom
  edgeEquiv :
    RetainedSubmoleculeEdge ambient submolecule ≃
      AtomIncidentTargetEdge target
  portEquiv :
    RetainedSubmoleculePort ambient submolecule ≃ target.incidence.Port
  lineSource : AtomIncidentTargetLine target → ambient.incidence.Line
  atomKind_map : ∀ atom,
    target.incidence.atomKind (atomEquiv atom) =
      ambient.incidence.atomKind atom.1
  edgeForm_map : ∀ edge,
    AtomSubmoleculeInducedEdgeForm ambient submolecule edge.1
      (target.incidence.edgeForm (edgeEquiv edge).1)
  portEdge_map : ∀ port,
    target.incidence.portEdge (portEquiv port) =
      (edgeEquiv port.edge).1
  portAtom_map : ∀ port,
    target.incidence.portAtom (portEquiv port) =
      atomEquiv port.atom
  portSide_map : ∀ port,
    target.incidence.portSide (portEquiv port) =
      ambient.incidence.portSide port.1
  lineOfEdge_map : ∀ edge,
    lineSource (edgeEquiv edge).line =
      ambient.incidence.lineOfEdge edge.1
  serialAt_map_iff :
    ∀ (atom : RetainedSubmoleculeAtom ambient submolecule)
      (bottom top : RetainedSubmoleculeEdge ambient submolecule),
      target.incidence.SerialAt (atomEquiv atom)
          (edgeEquiv bottom).1 (edgeEquiv top).1 ↔
        ambient.incidence.SerialAt atom.1 bottom.1 top.1

/-- A target realizes the printed atom-incidence core of a selected atom
set.  Empty-line, initial-link, and layer/lifespan completion remain separate
obligations. -/
def RealizesAtomSubmolecule (ambient target : MoleculeData)
    (submolecule : AtomSubmolecule ambient) : Prop :=
  Nonempty (AtomSubmoleculeRealization ambient target submolecule)

namespace AtomSubmoleculeRealization

/-- Every selected ambient atom has a unique target atom. -/
theorem selectedAtom_hasUniqueTarget {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (atom : RetainedSubmoleculeAtom ambient submolecule) :
    ∃! targetAtom : target.incidence.Atom,
      targetAtom = realization.atomEquiv atom := by
  refine ⟨realization.atomEquiv atom, rfl, ?_⟩
  intro candidate hCandidate
  exact hCandidate

/-- Every ambient edge meeting a selected atom is represented by exactly one
target edge. -/
theorem existsUnique_targetEdge {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (edge : ambient.incidence.Edge)
    (hMeets : EdgeMeetsAtomSubmolecule ambient submolecule edge) :
    ∃! targetEdge : AtomIncidentTargetEdge target,
      targetEdge = realization.edgeEquiv ⟨edge, hMeets⟩ := by
  refine ⟨realization.edgeEquiv ⟨edge, hMeets⟩, rfl, ?_⟩
  intro candidate hCandidate
  exact hCandidate

/-- Every target atom has a unique selected ambient preimage. -/
theorem targetAtom_hasUniqueSource {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (targetAtom : target.incidence.Atom) :
    ∃! atom : RetainedSubmoleculeAtom ambient submolecule,
      realization.atomEquiv atom = targetAtom := by
  refine ⟨realization.atomEquiv.symm targetAtom, by simp, ?_⟩
  intro candidate hCandidate
  apply realization.atomEquiv.injective
  simpa using hCandidate

/-- Every atom-incident target edge has a unique incident ambient edge
preimage.  No claim is made about target empty ends. -/
theorem targetEdge_hasUniqueSource {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (targetEdge : AtomIncidentTargetEdge target) :
    ∃! edge : RetainedSubmoleculeEdge ambient submolecule,
      realization.edgeEquiv edge = targetEdge := by
  refine ⟨realization.edgeEquiv.symm targetEdge, by simp, ?_⟩
  intro candidate hCandidate
  apply realization.edgeEquiv.injective
  simpa using hCandidate

/-- Every target port has a unique ambient port based at a selected atom. -/
theorem targetPort_hasUniqueSource {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (targetPort : target.incidence.Port) :
    ∃! port : RetainedSubmoleculePort ambient submolecule,
      realization.portEquiv port = targetPort := by
  refine ⟨realization.portEquiv.symm targetPort, by simp, ?_⟩
  intro candidate hCandidate
  apply realization.portEquiv.injective
  simpa using hCandidate

/-- Internal ambient bonds retain bond form. -/
theorem internalBond_targetForm {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (edge : RetainedSubmoleculeEdge ambient submolecule)
    (hInternal :
      BondInternalToAtomSubmolecule ambient submolecule edge.1) :
    target.incidence.edgeForm (realization.edgeEquiv edge).1 = .bond := by
  exact (realization.edgeForm_map edge).unique (.internalBond hInternal)

/-- Crossing ambient bonds become free nonempty target ends. -/
theorem crossingBond_targetForm {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (edge : RetainedSubmoleculeEdge ambient submolecule)
    (hCrossing :
      BondCrossesAtomSubmolecule ambient submolecule edge.1) :
    target.incidence.edgeForm (realization.edgeEquiv edge).1 =
      .nonemptyEnd .free := by
  exact (realization.edgeForm_map edge).unique (.crossingBond hCrossing)

/-- A retained existing non-bond end keeps its exact form and status. -/
theorem inheritedEnd_targetForm {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (edge : RetainedSubmoleculeEdge ambient submolecule)
    (hNotBond : ambient.incidence.edgeForm edge.1 ≠ .bond) :
    target.incidence.edgeForm (realization.edgeEquiv edge).1 =
      ambient.incidence.edgeForm edge.1 := by
  exact (realization.edgeForm_map edge).unique
    (.inheritedEnd hNotBond edge.2)

/-- An atom-incident target edge is not empty.  This does not exclude
additional empty target particle lines, whose allocation is not determined
by Definition 8.1(3). -/
theorem atomIncidentTargetEdge_ne_emptyEnd {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (targetEdge : AtomIncidentTargetEdge target) :
    target.incidence.edgeForm targetEdge.1 ≠ .emptyEnd := by
  intro hEmpty
  rcases targetEdge.2 with ⟨port, hPortEdge⟩
  have hTargetPorts :=
    target.incidence.portsOfEdge_eq_empty_of_emptyEnd
      realization.targetWellFormed.emptyEndsHaveNoPorts hEmpty
  have hMapped : port ∈ target.incidence.portsOfEdge targetEdge.1 := by
    simpa using hPortEdge
  rw [hTargetPorts] at hMapped
  simp at hMapped

/-- Port sides are preserved exactly. -/
theorem targetPortSide_eq {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (port : RetainedSubmoleculePort ambient submolecule) :
    target.incidence.portSide (realization.portEquiv port) =
      ambient.incidence.portSide port.1 :=
  realization.portSide_map port

/-- Every atom-incident target line fragment belongs to the ambient particle
line owning each represented edge. -/
theorem targetLine_edgeSource {ambient target : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target submolecule)
    (edge : RetainedSubmoleculeEdge ambient submolecule) :
    ambient.incidence.lineOfEdge edge.1 =
      realization.lineSource (realization.edgeEquiv edge).line :=
  (realization.lineOfEdge_map edge).symm

end AtomSubmoleculeRealization

/-! ## C-reduction bridge -/

/-- A constructed C-molecule topological reduction together with exact
evidence that its molecule data realizes a specified atom-submolecule of an
ambient molecule. -/
structure CMoleculeReductionRealizesAtomSubmolecule
    (d N ell : ℕ) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (tau : ℝ≥0) (ambient : MoleculeData)
    (submolecule : AtomSubmolecule ambient) where
  candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau
  realization :
    AtomSubmoleculeRealization ambient candidate.data submolecule

namespace CMoleculeReductionRealizesAtomSubmolecule

/-- Realizability by a C-molecule forces every selected ambient atom to be a
C-atom; this is derived from exact atom-kind preservation, not assumed as a
closure condition. -/
theorem selectedAtom_isC {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0} {ambient : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (witness : CMoleculeReductionRealizesAtomSubmolecule
      d N ell epsilon gamma tau ambient submolecule)
    (atom : ambient.incidence.Atom) (hAtom : atom ∈ submolecule) :
    ambient.incidence.atomKind atom = .C := by
  let retained : RetainedSubmoleculeAtom ambient submolecule := ⟨atom, hAtom⟩
  have hTarget :
      witness.candidate.data.incidence.atomKind
          (witness.realization.atomEquiv retained) = .C :=
    witness.candidate.isCMolecule (witness.realization.atomEquiv retained)
  rw [witness.realization.atomKind_map retained] at hTarget
  exact hTarget

/-- The selected ambient atom set has exactly the number of atoms in the
realizing C-molecule reduction. -/
theorem card_selected_eq_atomCount {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0} {ambient : MoleculeData}
    {submolecule : AtomSubmolecule ambient}
    (witness : CMoleculeReductionRealizesAtomSubmolecule
      d N ell epsilon gamma tau ambient submolecule) :
    submolecule.card = witness.candidate.data.incidence.atomCount := by
  rw [← Fintype.card_coe]
  rw [Fintype.card_congr witness.realization.atomEquiv]
  exact Identity.card

end CMoleculeReductionRealizesAtomSubmolecule

end

end Boltzmann.Molecule
