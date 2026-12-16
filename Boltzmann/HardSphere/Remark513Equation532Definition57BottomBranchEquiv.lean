module

public import Boltzmann.HardSphere.Remark513Equation532Definition57CAtomRecollisionReduction

/-!
# Literal bottom-branch equivalence for the Definition-5.7 cluster bound

For a retained C-atom, each of its two actual bottom ports determines the
maximal O-serial segment immediately below it.  This module classifies that
literal branch as either a post-deletion bond or the bottom-most branch of
its physical particle line.  Conversely, it reconstructs a bond from the
bottom port at its upper retained endpoint and a particle line from the
first retained C-atom in its certified bottom-to-top traversal.

The resulting equivalence keeps port, bond, and line identities.  It is not
a finite-cardinality equivalence.  In particular, loops and parallel bonds
remain distinct.  The equivalence closes the conditional incidence reduction
and proves the per-cluster C-atom bound used toward Remark 5.13, equation
(5.32), without adding a new premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem atomOnLine_of_edgeAtAtomOnSide
    {M : RawIncidence} {atom : M.Atom} {side : Side} {edge : M.Edge}
    (hincidence : M.EdgeAtAtomOnSide atom side edge) :
    M.AtomOnLine atom (M.lineOfEdge edge) := by
  rcases (M.edgeAtAtomOnSide_iff atom side edge).mp hincidence with
    ⟨port, hportAtom, _hportSide, hportEdge⟩
  exact ⟨port, hportAtom, by rw [hportEdge]⟩

/-- Deleted-cluster connectivity can change particle lines only at a
retained C-atom.  Thus a line containing no C-atom is an isolated line in
the all-O-deleted edge quotient. -/
private theorem sameDeletedCluster_lineOwner_iff_of_noCAtomOnLine
    {M : RawIncidence} {first second : M.Edge} {line : M.Line}
    (hsame : M.SameDeletedCluster first second)
    (hnoC : ∀ atom : M.CAtom, ¬ M.AtomOnLine atom.1 line) :
    M.lineOfEdge first = line ↔ M.lineOfEdge second = line := by
  induction hsame with
  | rel first second hadj =>
      rcases hadj with hC | hO
      · rcases hC with
          ⟨atom, firstSide, secondSide, hatomKind, hfirst, hsecond⟩
        constructor
        · intro hfirstLine
          have hon : M.AtomOnLine atom line := by
            rw [← hfirstLine]
            exact atomOnLine_of_edgeAtAtomOnSide hfirst
          exact False.elim (hnoC ⟨atom, hatomKind⟩ hon)
        · intro hsecondLine
          have hon : M.AtomOnLine atom line := by
            rw [← hsecondLine]
            exact atomOnLine_of_edgeAtAtomOnSide hsecond
          exact False.elim (hnoC ⟨atom, hatomKind⟩ hon)
      · have howners := M.lineOfEdge_eq_of_oSerialAdjacent hO
        exact ⟨fun h => howners.symm.trans h,
          fun h => howners.trans h⟩
  | refl edge => exact Iff.rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every particle line owned by a deleted cluster with a retained C-atom
contains a retained C-atom itself. -/
private theorem exists_cAtomOnLine_of_exactClusterCAtoms_nonempty
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster) :
    ∃ atom : M.data.incidence.CAtom,
      M.data.incidence.AtomOnLine atom.1 line.1 := by
  by_contra hnone
  simp only [not_exists] at hnone
  rcases hcluster with ⟨clusterAtom, hclusterAtom⟩
  rw [definition57_mem_exactClusterCAtoms_iff] at hclusterAtom
  rcases hclusterAtom with
    ⟨edge, side, hedgeCluster, hedgeAtAtom⟩
  have hlineCluster : definition57ExactClusterOfLine M line.1 = cluster :=
    (definition57_mem_exactClusterLines_iff M cluster line.1).mp line.2
  let bottom := (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1
  have howners : definition57ExactClusterOfEdge M bottom =
      definition57ExactClusterOfEdge M edge := by
    exact hlineCluster.trans hedgeCluster.symm
  have hsame : M.data.incidence.SameDeletedCluster bottom edge :=
    (M.data.incidence.deletedClusterOfEdge_eq_iff bottom edge).mp howners
  have hlineIff := sameDeletedCluster_lineOwner_iff_of_noCAtomOnLine
    hsame hnone
  have hedgeLine : M.data.incidence.lineOfEdge edge = line.1 :=
    hlineIff.mp (M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line.1)
  have hon : M.data.incidence.AtomOnLine clusterAtom.1 line.1 := by
    rw [← hedgeLine]
    exact atomOnLine_of_edgeAtAtomOnSide hedgeAtAtom
  exact hnone clusterAtom hon

private theorem bottom_not_emptyEnd_of_atomOnLine
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {line : M.Line} {atom : M.Atom}
    (hon : M.AtomOnLine atom line) :
    M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
  intro hempty
  rcases hon with ⟨port, hportAtom, hportLine⟩
  have hedgeMem : M.portEdge port ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line (M.portEdge port)).mpr hportLine
  rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty] at hedgeMem
  have hedgeEq : M.portEdge port = (hpath.lineEnds.bottomEndOf line).1 := by
    simpa using hedgeMem
  have hincidence : M.EdgeAtAtomOnSide atom (M.portSide port)
      (hpath.lineEnds.bottomEndOf line).1 := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨port, hportAtom, rfl, hedgeEq⟩
  exact hpath.not_edgeAtAtomOnSide_of_emptyEnd
    hempty atom (M.portSide port) hincidence

private theorem atom_mem_traversalAtoms_of_atomOnLine
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {line : M.Line}
    (hbottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    (htop : M.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd)
    {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (hedges : walk.edges.toFinset = M.edgesOfLine line)
    {atom : M.Atom} (hon : M.AtomOnLine atom line) :
    atom ∈ walk.atoms := by
  rcases hon with ⟨port, hportAtom, hportLine⟩
  have hedgeMem : M.portEdge port ∈ walk.edges := by
    have : M.portEdge port ∈ walk.edges.toFinset := by
      rw [hedges, M.mem_edgesOfLine]
      exact hportLine
    simpa using this
  have hincidence : M.EdgeAtAtomOnSide atom (M.portSide port)
      (M.portEdge port) := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨port, hportAtom, rfl, rfl⟩
  cases hside : M.portSide port with
  | bottom =>
      have hbottomIncidence : M.EdgeAtAtomOnSide atom .bottom
          (M.portEdge port) := by simpa [hside] using hincidence
      rcases hpath.exists_transition_or_eq_top_of_bottom_incidence
          walk hedgeMem hbottomIncidence with htransition | hedgeTop
      · rcases htransition with ⟨upper, htransition⟩
        exact walk.atom_mem_atoms_of_mem_transitions htransition
      · exact False.elim
          (hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
            (hpath.lineEnds.topEndOf line).2 htop atom
              (by simpa only [hedgeTop] using hbottomIncidence))
  | top =>
      have htopIncidence : M.EdgeAtAtomOnSide atom .top
          (M.portEdge port) := by simpa [hside] using hincidence
      rcases hpath.eq_incoming_or_exists_transition_of_top_incidence
          walk hedgeMem htopIncidence with hedgeBottom | htransition
      · exact False.elim
          (hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
            (hpath.lineEnds.bottomEndOf line).2 hbottom atom
              (by simpa only [hedgeBottom] using htopIncidence))
      · rcases htransition with ⟨lower, htransition⟩
        exact walk.atom_mem_atoms_of_mem_transitions htransition

/-- Every complete oriented traversal of a line in a C-nonempty deleted
cluster records at least one C-atom. -/
private theorem traversal_has_cAtom_of_exactClusterCAtoms_nonempty
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster)
    {start : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal
      (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1 start
      (M.wellFormed.lineEndWellFormed.topEndOf line.1).1)
    (hedges : walk.edges.toFinset = M.data.incidence.edgesOfLine line.1) :
    ∃ atom ∈ walk.atoms, M.data.incidence.atomKind atom = .C := by
  rcases exists_cAtomOnLine_of_exactClusterCAtoms_nonempty
      M cluster hcluster line with ⟨atom, hon⟩
  have hbottom := bottom_not_emptyEnd_of_atomOnLine
    M.wellFormed.linePathWellFormed hon
  have htop : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.topEndOf line.1).1 ≠ .emptyEnd :=
    (M.wellFormed.linePathWellFormed
      |>.exists_traversal_of_bottom_not_emptyEnd line.1 hbottom).1
  exact ⟨atom.1,
    atom_mem_traversalAtoms_of_atomOnLine
      M.wellFormed.linePathWellFormed hbottom htop walk hedges hon,
    atom.2⟩

/-- Intrinsic traversal-first retained C-atom.  The constructors follow the
actual bottom-to-top traversal, crossing precisely O-serial transitions
until the first C-atom is reached. -/
private inductive FirstCTransition {M : RawIncidence} :
    {incoming top : M.Edge} → {start : M.Atom} →
      M.LineTraversal incoming start top →
        M.Edge → M.Atom → M.Edge → Prop where
  | finish_here {incoming top : M.Edge} {atom : M.Atom}
      (serial : M.SerialAt atom incoming top)
      (isC : M.atomKind atom = .C) :
      FirstCTransition (.finish serial) incoming atom top
  | step_here {incoming bond top : M.Edge} {child parent : M.Atom}
      (serial : M.SerialAt child incoming bond)
      (parentVia : M.ParentVia bond parent child)
      (rest : M.LineTraversal bond parent top)
      (isC : M.atomKind child = .C) :
      FirstCTransition (.step serial parentVia rest) incoming child bond
  | step_later {incoming bond top lower upper : M.Edge}
      {child parent atom : M.Atom}
      (serial : M.SerialAt child incoming bond)
      (parentVia : M.ParentVia bond parent child)
      (rest : M.LineTraversal bond parent top)
      (isO : M.atomKind child = .O)
      (first : FirstCTransition rest lower atom upper) :
      FirstCTransition (.step serial parentVia rest) lower atom upper

namespace FirstCTransition

private theorem exists_of_exists_cAtom_mem_atoms
    {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (hexists : ∃ atom ∈ walk.atoms, M.atomKind atom = .C) :
    ∃ lower atom upper, FirstCTransition walk lower atom upper := by
  induction walk with
  | @finish incoming top atom serial =>
      rcases hexists with ⟨witness, hwitness, hwitnessC⟩
      simp only [RawIncidence.LineTraversal.atoms,
        List.mem_singleton] at hwitness
      subst witness
      exact ⟨incoming, atom, top, .finish_here serial hwitnessC⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      by_cases hchildC : M.atomKind child = .C
      · exact ⟨incoming, child, bond,
          .step_here serial parentVia rest hchildC⟩
      · have hchildO : M.atomKind child = .O := by
          cases hkind : M.atomKind child with
          | C => exact False.elim (hchildC hkind)
          | O => rfl
        have hrestExists : ∃ atom ∈ rest.atoms,
            M.atomKind atom = .C := by
          rcases hexists with ⟨atom, hatom, hatomC⟩
          simp only [RawIncidence.LineTraversal.atoms,
            List.mem_cons] at hatom
          rcases hatom with rfl | hatom
          · exact False.elim (hchildC hatomC)
          · exact ⟨atom, hatom, hatomC⟩
        rcases ih hrestExists with ⟨lower, atom, upper, hfirst⟩
        exact ⟨lower, atom, upper,
          .step_later serial parentVia rest hchildO hfirst⟩

private theorem isC
    {M : RawIncidence} {incoming top lower upper : M.Edge}
    {start atom : M.Atom} {walk : M.LineTraversal incoming start top}
    (first : FirstCTransition walk lower atom upper) :
    M.atomKind atom = .C := by
  induction first with
  | finish_here _ hC => exact hC
  | step_here _ _ _ hC => exact hC
  | step_later _ _ _ _ _ ih => exact ih

private theorem transition_mem
    {M : RawIncidence} {incoming top lower upper : M.Edge}
    {start atom : M.Atom} {walk : M.LineTraversal incoming start top}
    (first : FirstCTransition walk lower atom upper) :
    (lower, atom, upper) ∈ walk.transitions := by
  induction first with
  | finish_here => simp
  | step_here => simp
  | step_later _ _ _ _ _ ih => simp [ih]

/-- The traversal incoming edge and the lower edge at the first C-atom lie
in the same actual maximal O-serial segment. -/
private theorem sameMaximalOvSegment_incoming_lower
    {M : RawIncidence} {incoming top lower upper : M.Edge}
    {start atom : M.Atom} {walk : M.LineTraversal incoming start top}
    (first : FirstCTransition walk lower atom upper) :
    M.SameMaximalOvSegment incoming lower := by
  induction first with
  | finish_here => exact M.sameMaximalOvSegment_refl _
  | step_here => exact M.sameMaximalOvSegment_refl _
  | @step_later incoming bond top lower upper child parent atom
      serial parentVia rest hO hfirst ih =>
      exact M.sameMaximalOvSegment_trans
        (M.sameMaximalOvSegment_of_oSerialNext
          ⟨child, hO, serial⟩) ih

/-- The traversal-first transition is unique, including both adjacent edge
identities and the retained atom identity. -/
private theorem unique
    {M : RawIncidence} {incoming top lower₁ upper₁ lower₂ upper₂ : M.Edge}
    {start atom₁ atom₂ : M.Atom}
    {walk : M.LineTraversal incoming start top}
    (first₁ : FirstCTransition walk lower₁ atom₁ upper₁)
    (first₂ : FirstCTransition walk lower₂ atom₂ upper₂) :
    lower₁ = lower₂ ∧ atom₁ = atom₂ ∧ upper₁ = upper₂ := by
  induction first₁ with
  | finish_here serial hC =>
      cases first₂ with
      | finish_here => exact ⟨rfl, rfl, rfl⟩
  | step_here serial parentVia rest hC =>
      cases first₂ with
      | step_here => exact ⟨rfl, rfl, rfl⟩
      | step_later _ _ _ hO first =>
          exact False.elim (by rw [hC] at hO; cases hO)
  | step_later serial parentVia rest hO first ih =>
      cases first₂ with
      | step_here _ _ _ hC =>
          exact False.elim (by rw [hC] at hO; cases hO)
      | step_later _ _ _ _ second => exact ih second

end FirstCTransition

private theorem ovSegment_eq_firstEdge_of_mem_of_no_predecessor
    {M : RawIncidence} (segment : M.OvSegment) {edge : M.Edge}
    (hedge : edge ∈ segment.edges)
    (hno : ∀ previous : M.Edge, ¬ M.OSerialNext previous edge) :
    edge = segment.firstEdge := by
  rcases hlist : segment.edges with _ | ⟨first, rest⟩
  · exact False.elim (segment.nonempty hlist)
  · rw [show segment.firstEdge = first by
        simp [RawIncidence.OvSegment.firstEdge, hlist]]
    rw [hlist] at hedge
    simp only [List.mem_cons] at hedge
    rcases hedge with rfl | hedge
    · rfl
    · cases hrest : rest with
      | nil => simp [hrest] at hedge
      | cons second tail =>
          have hchain : M.OSerialNext first second ∧
              (second :: tail).IsChain M.OSerialNext := by
            simpa [hlist, hrest] using segment.chain
          by_cases hedgeSecond : edge = second
          · subst edge
            exact False.elim (hno first hchain.1)
          · let suffix : M.OvSegment :=
              { edges := second :: tail
                nonempty := by simp
                nodup := by
                  have hnodup : (first :: second :: tail).Nodup := by
                    simpa [hlist, hrest] using segment.nodup
                  exact hnodup.tail
                chain := hchain.2 }
            have hedgeSuffix : edge ∈ suffix.edges := by
              simpa [suffix, hrest] using hedge
            have hedgeFirst := ovSegment_eq_firstEdge_of_mem_of_no_predecessor
              suffix hedgeSuffix hno
            have : edge = second := by
              simpa [suffix, RawIncidence.OvSegment.firstEdge] using hedgeFirst
            exact False.elim (hedgeSecond this)
termination_by segment.edges.length
decreasing_by simp [hlist, hrest]

private theorem ovSegment_eq_firstEdge_of_cAtom_top_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (atom : M.CAtom) {edge : M.Edge}
    (hedge : edge ∈ segment.edges)
    (hincidence : M.EdgeAtAtomOnSide atom.1 .top edge) :
    edge = segment.firstEdge := by
  rcases hlist : segment.edges with _ | ⟨first, rest⟩
  · exact False.elim (segment.nonempty hlist)
  · rw [show segment.firstEdge = first by
      simp [RawIncidence.OvSegment.firstEdge, hlist]]
    rw [hlist] at hedge
    simp only [List.mem_cons] at hedge
    rcases hedge with rfl | hedge
    · rfl
    · cases hrest : rest with
      | nil => simp [hrest] at hedge
      | cons second tail =>
          have hchain : M.OSerialNext first second ∧
              (second :: tail).IsChain M.OSerialNext := by
            simpa [hlist, hrest] using segment.chain
          let suffix : M.OvSegment :=
            { edges := second :: tail
              nonempty := by simp
              nodup := by
                have hnodup : (first :: second :: tail).Nodup := by
                  simpa [hlist, hrest] using segment.nodup
                exact hnodup.tail
              chain := hchain.2 }
          have hedgeSuffix : edge ∈ suffix.edges := by
            simpa [suffix, hrest] using hedge
          have hedgeSecond :=
            ovSegment_eq_firstEdge_of_cAtom_top_incidence
              hpath suffix atom hedgeSuffix hincidence
          have hedgeEq : edge = second := by
            simpa [suffix, RawIncidence.OvSegment.firstEdge] using hedgeSecond
          rcases hchain.1 with ⟨transitionAtom, htransitionO, hserial⟩
          have hatom : atom.1 = transitionAtom :=
            hpath.eq_atom_of_edgeAtAtomOnSide hincidence
              (by simpa [hedgeEq] using hserial.2.1)
          have : M.atomKind atom.1 = .O := by
            rw [hatom]
            exact htransitionO
          rw [atom.2] at this
          cases this
termination_by segment.edges.length
decreasing_by simp [hlist, hrest]

private theorem ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (atom : M.CAtom) {edge : M.Edge}
    (hedge : edge ∈ segment.edges)
    (hincidence : M.EdgeAtAtomOnSide atom.1 .bottom edge) :
    edge = segment.lastEdge := by
  rcases hlist : segment.edges with _ | ⟨first, rest⟩
  · exact False.elim (segment.nonempty hlist)
  · cases hrest : rest with
    | nil =>
        rw [hlist, hrest] at hedge
        simpa [RawIncidence.OvSegment.lastEdge, hlist, hrest] using hedge
    | cons second tail =>
        have hchain : M.OSerialNext first second ∧
            (second :: tail).IsChain M.OSerialNext := by
          simpa [hlist, hrest] using segment.chain
        rw [hlist] at hedge
        simp only [List.mem_cons] at hedge
        rcases hedge with rfl | hedge
        · rcases hchain.1 with ⟨transitionAtom, htransitionO, hserial⟩
          have hatom : atom.1 = transitionAtom :=
            hpath.eq_atom_of_edgeAtAtomOnSide hincidence hserial.1
          have : M.atomKind atom.1 = .O := by
            rw [hatom]
            exact htransitionO
          rw [atom.2] at this
          cases this
        · let suffix : M.OvSegment :=
            { edges := second :: tail
              nonempty := by simp
              nodup := by
                have hnodup : (first :: second :: tail).Nodup := by
                  simpa [hlist, hrest] using segment.nodup
                exact hnodup.tail
              chain := hchain.2 }
          have hedgeSuffix : edge ∈ suffix.edges := by
            simpa [suffix, hrest] using hedge
          have hedgeLast :=
            ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
              hpath suffix atom hedgeSuffix hincidence
          simpa [suffix, RawIncidence.OvSegment.lastEdge, hlist, hrest]
            using hedgeLast
termination_by segment.edges.length
decreasing_by simp [hlist, hrest]

/-- The maximal O-segment ending at the traversal-first C-atom begins at
the certified particle-line bottom end and ends at that C-atom's actual
lower edge. -/
private theorem FirstCTransition.orientedSegment_first_last
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (line : M.Line)
    (hbottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {start : M.Atom}
    {walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1}
    {lower upper : M.Edge} {atom : M.Atom}
    (first : FirstCTransition walk lower atom upper) :
    let edgeClass := M.maximalOvSegmentOf lower
    let segment := M.orientedCSkeletonEdge hpath edgeClass
    segment.firstEdge = (hpath.lineEnds.bottomEndOf line).1 ∧
      segment.lastEdge = lower := by
  let bottom := (hpath.lineEnds.bottomEndOf line).1
  let edgeClass := M.maximalOvSegmentOf lower
  let segment := M.orientedCSkeletonEdge hpath edgeClass
  have hsame : M.SameMaximalOvSegment bottom lower :=
    first.sameMaximalOvSegment_incoming_lower
  have hbottomClass : bottom ∈ edgeClass.1 := by
    change bottom ∈ M.maximalOvSegmentEdges lower
    rw [M.mem_maximalOvSegmentEdges]
    exact M.sameMaximalOvSegment_symm hsame
  have hlowerClass : lower ∈ edgeClass.1 := by
    exact M.mem_maximalOvSegmentOf lower
  have hbottomSegment : bottom ∈ segment.edges := by
    have : bottom ∈ segment.edges.toFinset := by
      rw [M.orientedCSkeletonEdge_toFinset hpath edgeClass]
      exact hbottomClass
    simpa using this
  have hlowerSegment : lower ∈ segment.edges := by
    have : lower ∈ segment.edges.toFinset := by
      rw [M.orientedCSkeletonEdge_toFinset hpath edgeClass]
      exact hlowerClass
    simpa using this
  have hnoPredecessor : ∀ previous : M.Edge,
      ¬ M.OSerialNext previous bottom := by
    intro previous hprevious
    rcases hprevious with ⟨transitionAtom, _hO, hserial⟩
    exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
      (hpath.lineEnds.bottomEndOf line).2 hbottom transitionAtom hserial.2.1
  have hfirst : segment.firstEdge = bottom :=
    (ovSegment_eq_firstEdge_of_mem_of_no_predecessor
      segment hbottomSegment hnoPredecessor).symm
  let cAtom : M.CAtom := ⟨atom, first.isC⟩
  have hserial : M.SerialAt atom lower upper :=
    walk.serialAt_of_mem_transitions first.transition_mem
  have hlast : segment.lastEdge = lower :=
    (ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
      hpath segment cAtom hlowerSegment hserial.1).symm
  exact ⟨hfirst, hlast⟩

/-- The bottom-most branch of a C-bearing particle line becomes a literal
one-ended edge, never a post-deletion bond. -/
private theorem FirstCTransition.cSkeletonEdgeForm_eq_nonemptyEnd
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (line : M.Line)
    (hbottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {start : M.Atom}
    {walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1}
    {lower upper : M.Edge} {atom : M.Atom}
    (first : FirstCTransition walk lower atom upper) :
    M.cSkeletonEdgeForm hpath (M.maximalOvSegmentOf lower) =
      .nonemptyEnd := by
  let edgeClass := M.maximalOvSegmentOf lower
  let segment := M.orientedCSkeletonEdge hpath edgeClass
  have hends := first.orientedSegment_first_last hpath line hbottom
  change segment.firstEdge = (hpath.lineEnds.bottomEndOf line).1 ∧
      segment.lastEdge = lower at hends
  have htopEmpty : M.cAtomsAtEdgeSide segment.firstEdge .top = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro cAtom hmem
    have hincidence : M.EdgeAtAtomOnSide cAtom.1 .top segment.firstEdge :=
      (M.mem_cAtomsAtEdgeSide segment.firstEdge .top cAtom).mp hmem
    rw [hends.1] at hincidence
    exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
      (hpath.lineEnds.bottomEndOf line).2 hbottom cAtom.1 hincidence
  let cAtom : M.CAtom := ⟨atom, first.isC⟩
  have hserial : M.SerialAt atom lower upper :=
    walk.serialAt_of_mem_transitions first.transition_mem
  have hbottomMem : cAtom ∈ M.cAtomsAtEdgeSide segment.lastEdge .bottom := by
    rw [M.mem_cAtomsAtEdgeSide]
    simpa only [hends.2] using hserial.1
  have hbottomCardPos : 0 <
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card :=
    Finset.card_pos.mpr ⟨cAtom, hbottomMem⟩
  have hbottomCardLe :=
    M.card_cAtomsAtEdgeSide_le_one hpath segment.lastEdge .bottom
  have hbottomCard :
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 := by
    omega
  rw [M.cSkeletonEdgeForm_eq_nonemptyEnd_iff]
  change (M.cAtomsAtEdgeSide segment.firstEdge .top).card +
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1
  rw [htopEmpty, hbottomCard]
  simp

/-- If a traversal begins immediately above an already encountered C-atom,
then the segment ending at its first later C-atom has two literal C-boundary
slots and is a post-deletion bond. -/
private theorem FirstCTransition.cSkeletonEdgeForm_eq_bond_of_incoming_top_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    {walk : M.LineTraversal incoming start top}
    (first : FirstCTransition walk lower atom upper)
    (prior : M.CAtom)
    (hprior : M.EdgeAtAtomOnSide prior.1 .top incoming) :
    M.cSkeletonEdgeForm hpath (M.maximalOvSegmentOf lower) = .bond := by
  let edgeClass := M.maximalOvSegmentOf lower
  let segment := M.orientedCSkeletonEdge hpath edgeClass
  have hsame : M.SameMaximalOvSegment incoming lower :=
    first.sameMaximalOvSegment_incoming_lower
  have hincomingClass : incoming ∈ edgeClass.1 := by
    change incoming ∈ M.maximalOvSegmentEdges lower
    rw [M.mem_maximalOvSegmentEdges]
    exact M.sameMaximalOvSegment_symm hsame
  have hlowerClass : lower ∈ edgeClass.1 :=
    M.mem_maximalOvSegmentOf lower
  have hincomingSegment : incoming ∈ segment.edges := by
    have : incoming ∈ segment.edges.toFinset := by
      rw [M.orientedCSkeletonEdge_toFinset hpath edgeClass]
      exact hincomingClass
    simpa using this
  have hlowerSegment : lower ∈ segment.edges := by
    have : lower ∈ segment.edges.toFinset := by
      rw [M.orientedCSkeletonEdge_toFinset hpath edgeClass]
      exact hlowerClass
    simpa using this
  have hfirst : segment.firstEdge = incoming :=
    (ovSegment_eq_firstEdge_of_cAtom_top_incidence
      hpath segment prior hincomingSegment hprior).symm
  let current : M.CAtom := ⟨atom, first.isC⟩
  have hserial : M.SerialAt atom lower upper :=
    walk.serialAt_of_mem_transitions first.transition_mem
  have hlast : segment.lastEdge = lower :=
    (ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
      hpath segment current hlowerSegment hserial.1).symm
  have htopMem : prior ∈
      M.cAtomsAtEdgeSide segment.firstEdge .top := by
    rw [M.mem_cAtomsAtEdgeSide]
    simpa only [hfirst] using hprior
  have hbottomMem : current ∈
      M.cAtomsAtEdgeSide segment.lastEdge .bottom := by
    rw [M.mem_cAtomsAtEdgeSide]
    simpa only [hlast] using hserial.1
  have htopPos : 0 <
      (M.cAtomsAtEdgeSide segment.firstEdge .top).card :=
    Finset.card_pos.mpr ⟨prior, htopMem⟩
  have hbottomPos : 0 <
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card :=
    Finset.card_pos.mpr ⟨current, hbottomMem⟩
  have htopLe := M.card_cAtomsAtEdgeSide_le_one
    hpath segment.firstEdge .top
  have hbottomLe := M.card_cAtomsAtEdgeSide_le_one
    hpath segment.lastEdge .bottom
  have htopCard : (M.cAtomsAtEdgeSide segment.firstEdge .top).card = 1 := by
    omega
  have hbottomCard :
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 := by
    omega
  rw [M.cSkeletonEdgeForm_eq_bond_iff]
  change (M.cAtomsAtEdgeSide segment.firstEdge .top).card +
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 2
  rw [htopCard, hbottomCard]

/-- Every C-transition in a certified line traversal is either the unique
traversal-first C-transition or its incoming maximal segment is a literal
post-deletion bond. -/
private theorem cTransition_first_or_cSkeletonBond
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (htransition : (lower, atom, upper) ∈ walk.transitions)
    (hC : M.atomKind atom = .C) :
    FirstCTransition walk lower atom upper ∨
      M.cSkeletonEdgeForm hpath (M.maximalOvSegmentOf lower) = .bond := by
  induction walk with
  | @finish incoming top start serial =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_singleton, Prod.mk.injEq] at htransition
      rcases htransition with ⟨rfl, rfl, rfl⟩
      exact Or.inl (.finish_here serial hC)
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_cons] at htransition
      rcases htransition with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        exact Or.inl (.step_here serial parentVia rest hC)
      · rcases ih htail with hfirst | hbond
        · cases hkind : M.atomKind child with
          | C =>
              exact Or.inr
                (hfirst.cSkeletonEdgeForm_eq_bond_of_incoming_top_incidence
                  hpath ⟨child, hkind⟩ serial.2.1)
          | O =>
              exact Or.inl
                (.step_later serial parentVia rest hkind hfirst)
        · exact Or.inr hbond

private theorem exactClusterOfPortEdge_eq_cluster
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branch : Definition57ExactClusterBottomBranch M cluster) :
    definition57ExactClusterOfEdge M
        (M.data.incidence.portEdge branch.2.1) = cluster := by
  have hAtomMem := branch.1.2
  rw [definition57_mem_exactClusterCAtoms_iff] at hAtomMem
  rcases hAtomMem with ⟨witness, side, hwitnessOwner, hwitnessAt⟩
  have hbranchAt : M.data.incidence.EdgeAtAtomOnSide branch.1.1.1 .bottom
      (M.data.incidence.portEdge branch.2.1) :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge branch.2.2
  have hsame : M.data.incidence.SameDeletedCluster
      (M.data.incidence.portEdge branch.2.1) witness :=
    Relation.EqvGen.rel _ _ (Or.inl
      ⟨branch.1.1.1, .bottom, side, branch.1.1.2,
        hbranchAt, hwitnessAt⟩)
  have howners : definition57ExactClusterOfEdge M
      (M.data.incidence.portEdge branch.2.1) =
        definition57ExactClusterOfEdge M witness :=
    (M.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr hsame
  exact howners.trans hwitnessOwner

private theorem bottomBranch_oriented_lastEdge
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branch : Definition57ExactClusterBottomBranch M cluster) :
    let lower := M.data.incidence.portEdge branch.2.1
    let edgeClass := M.data.incidence.maximalOvSegmentOf lower
    let segment := M.data.incidence.orientedCSkeletonEdge
      M.wellFormed.linePathWellFormed edgeClass
    segment.lastEdge = lower := by
  let lower := M.data.incidence.portEdge branch.2.1
  let edgeClass := M.data.incidence.maximalOvSegmentOf lower
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed edgeClass
  have hlowerClass : lower ∈ edgeClass.1 :=
    M.data.incidence.mem_maximalOvSegmentOf lower
  have hlowerSegment : lower ∈ segment.edges := by
    have : lower ∈ segment.edges.toFinset := by
      rw [M.data.incidence.orientedCSkeletonEdge_toFinset
        M.wellFormed.linePathWellFormed edgeClass]
      exact hlowerClass
    simpa using this
  have hincidence : M.data.incidence.EdgeAtAtomOnSide
      branch.1.1.1 .bottom lower :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge branch.2.2
  exact (ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
    M.wellFormed.linePathWellFormed segment branch.1.1
      hlowerSegment hincidence).symm

/-- Every literal bottom branch becomes either a post-deletion bond or a
one-ended segment; the empty-end alternative is impossible because its
upper boundary contains the branch's retained C-atom. -/
private theorem bottomBranch_cSkeletonEdgeForm_eq_bond_or_nonemptyEnd
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branch : Definition57ExactClusterBottomBranch M cluster) :
    let lower := M.data.incidence.portEdge branch.2.1
    let edgeClass := M.data.incidence.maximalOvSegmentOf lower
    M.data.incidence.cSkeletonEdgeForm
        M.wellFormed.linePathWellFormed edgeClass = .bond ∨
      M.data.incidence.cSkeletonEdgeForm
        M.wellFormed.linePathWellFormed edgeClass = .nonemptyEnd := by
  let lower := M.data.incidence.portEdge branch.2.1
  let edgeClass := M.data.incidence.maximalOvSegmentOf lower
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed edgeClass
  have hlast := bottomBranch_oriented_lastEdge M cluster branch
  change segment.lastEdge = lower at hlast
  have hincidence : M.data.incidence.EdgeAtAtomOnSide
      branch.1.1.1 .bottom lower :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge branch.2.2
  have hmem : branch.1.1 ∈
      M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom := by
    rw [M.data.incidence.mem_cAtomsAtEdgeSide]
    simpa only [hlast] using hincidence
  have hbottomPos : 0 <
      (M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card :=
    Finset.card_pos.mpr ⟨branch.1.1, hmem⟩
  have hbottomLe := M.data.incidence.card_cAtomsAtEdgeSide_le_one
    M.wellFormed.linePathWellFormed segment.lastEdge .bottom
  have hbottomCard :
      (M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 := by
    omega
  have htopLe := M.data.incidence.card_cAtomsAtEdgeSide_le_one
    M.wellFormed.linePathWellFormed segment.firstEdge .top
  have hslot : M.data.incidence.cSkeletonEndpointSlotNumber
      M.wellFormed.linePathWellFormed edgeClass = 1 ∨
      M.data.incidence.cSkeletonEndpointSlotNumber
        M.wellFormed.linePathWellFormed edgeClass = 2 := by
    change (M.data.incidence.cAtomsAtEdgeSide segment.firstEdge .top).card +
        (M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 ∨
      (M.data.incidence.cAtomsAtEdgeSide segment.firstEdge .top).card +
        (M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 2
    omega
  rcases hslot with hslot | hslot
  · exact Or.inr
      ((M.data.incidence.cSkeletonEdgeForm_eq_nonemptyEnd_iff
        M.wellFormed.linePathWellFormed edgeClass).mpr hslot)
  · exact Or.inl
      ((M.data.incidence.cSkeletonEdgeForm_eq_bond_iff
        M.wellFormed.linePathWellFormed edgeClass).mpr hslot)

private theorem maximalSegmentFirstEdge_owner_eq_cluster
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branch : Definition57ExactClusterBottomBranch M cluster) :
    let lower := M.data.incidence.portEdge branch.2.1
    let edgeClass := M.data.incidence.maximalOvSegmentOf lower
    let segment := M.data.incidence.orientedCSkeletonEdge
      M.wellFormed.linePathWellFormed edgeClass
    definition57ExactClusterOfEdge M segment.firstEdge = cluster := by
  let lower := M.data.incidence.portEdge branch.2.1
  let edgeClass := M.data.incidence.maximalOvSegmentOf lower
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed edgeClass
  have hlowerSegment : lower ∈ segment.edges := by
    have : lower ∈ segment.edges.toFinset := by
      rw [M.data.incidence.orientedCSkeletonEdge_toFinset
        M.wellFormed.linePathWellFormed edgeClass]
      exact M.data.incidence.mem_maximalOvSegmentOf lower
    simpa using this
  have hsame : M.data.incidence.SameDeletedCluster segment.firstEdge lower :=
    definition57SameDeletedCluster_of_sameMaximalOvSegment
      (segment.sameMaximalOvSegment_firstEdge_of_mem hlowerSegment)
  have howners : definition57ExactClusterOfEdge M segment.firstEdge =
      definition57ExactClusterOfEdge M lower :=
    (M.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr hsame
  exact howners.trans (exactClusterOfPortEdge_eq_cluster M cluster branch)

/-- Physical branch classification: a retained C-atom's actual bottom port
is sent to its literal post-deletion bond when the maximal segment has two
C-boundary slots, and otherwise to its actual particle-line identity. -/
private noncomputable def classifyBottomBranch
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterBottomBranch M cluster →
      Definition57ExactClusterBond M cluster ⊕
        Definition57ExactClusterParticleLine M cluster := fun branch => by
  let lower := M.data.incidence.portEdge branch.2.1
  let edgeClass := M.data.incidence.maximalOvSegmentOf lower
  by_cases hbond : M.data.incidence.cSkeletonEdgeForm
      M.wellFormed.linePathWellFormed edgeClass = .bond
  · exact Sum.inl ⟨⟨edgeClass, hbond⟩,
      maximalSegmentFirstEdge_owner_eq_cluster M cluster branch⟩
  · let line := M.data.incidence.lineOfEdge lower
    refine Sum.inr ⟨line, ?_⟩
    rw [definition57_mem_exactClusterLines_iff]
    exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
      M line lower rfl).symm.trans
        (exactClusterOfPortEdge_eq_cluster M cluster branch)

private theorem bottomBranch_eq_of_portEdge_eq
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    {first second : Definition57ExactClusterBottomBranch M cluster}
    (hedge : M.data.incidence.portEdge first.2.1 =
      M.data.incidence.portEdge second.2.1) :
    first = second := by
  have hfirstIncidence : M.data.incidence.EdgeAtAtomOnSide
      first.1.1.1 .bottom (M.data.incidence.portEdge first.2.1) :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge first.2.2
  have hsecondIncidence : M.data.incidence.EdgeAtAtomOnSide
      second.1.1.1 .bottom (M.data.incidence.portEdge first.2.1) := by
    have := M.data.incidence.edgeAtAtomOnBottom_portEdge second.2.2
    simpa only [hedge] using this
  have hatomVal : first.1.1.1 = second.1.1.1 :=
    M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      hfirstIncidence hsecondIncidence
  have hatom : first.1 = second.1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hatomVal
  have hfirstSide : M.data.incidence.portSide first.2.1 = .bottom :=
    (M.data.incidence.mem_bottomPortsAt first.1.1.1 first.2.1).mp
      first.2.2 |>.2
  have hsecondSide : M.data.incidence.portSide second.2.1 = .bottom :=
    (M.data.incidence.mem_bottomPortsAt second.1.1.1 second.2.1).mp
      second.2.2 |>.2
  have hport : first.2.1 = second.2.1 :=
    M.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
      hedge hfirstSide hsecondSide
  cases first with
  | mk firstAtom firstPort =>
      cases second with
      | mk secondAtom secondPort =>
          dsimp only at hatom hport ⊢
          subst secondAtom
          congr
          exact Subtype.ext hport

/-- A line-bottom branch is characterized intrinsically by its actual line
owner and by becoming a one-ended (rather than bond) maximal O-segment. -/
private def IsFirstBottomBranchOfLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (line : Definition57ExactClusterParticleLine M cluster)
    (branch : Definition57ExactClusterBottomBranch M cluster) : Prop :=
  M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge branch.2.1) = line.1 ∧
    M.data.incidence.cSkeletonEdgeForm M.wellFormed.linePathWellFormed
        (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge branch.2.1)) = .nonemptyEnd

/-- Every particle line in a C-nonempty exact cluster has one and only one
literal bottom branch whose maximal O-segment is one-ended.  This is the
exact traversal-first existence, uniqueness, and exhaustivity statement. -/
private theorem existsUnique_firstBottomBranchOfLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster) :
    ∃! branch : Definition57ExactClusterBottomBranch M cluster,
      IsFirstBottomBranchOfLine M cluster line branch := by
  rcases exists_cAtomOnLine_of_exactClusterCAtoms_nonempty
      M cluster hcluster line with ⟨lineCAtom, hlineCAtom⟩
  have hbottom : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf line.1).1 ≠ .emptyEnd :=
    bottom_not_emptyEnd_of_atomOnLine
      M.wellFormed.linePathWellFormed hlineCAtom
  rcases M.wellFormed.linePathWellFormed
      |>.exists_traversal_of_bottom_not_emptyEnd line.1 hbottom with
    ⟨htop, start, walk, hnodupEdges, hnodupAtoms, hedges⟩
  have hhasC := traversal_has_cAtom_of_exactClusterCAtoms_nonempty
    M cluster hcluster line walk hedges
  rcases FirstCTransition.exists_of_exists_cAtom_mem_atoms walk hhasC with
    ⟨lower, atom, upper, first⟩
  have hserial : M.data.incidence.SerialAt atom lower upper :=
    walk.serialAt_of_mem_transitions first.transition_mem
  rcases (M.data.incidence.edgeAtAtomOnSide_iff atom .bottom lower).mp
      hserial.1 with ⟨port, hportAtom, hportSide, hportEdge⟩
  have hportMem : port ∈ M.data.incidence.bottomPortsAt atom :=
    (M.data.incidence.mem_bottomPortsAt atom port).mpr
      ⟨hportAtom, hportSide⟩
  have hlowerLine : M.data.incidence.lineOfEdge lower = line.1 := by
    have hsameOwner := M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
      first.sameMaximalOvSegment_incoming_lower
    exact hsameOwner.symm.trans
      (M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line.1)
  have hlineCluster : definition57ExactClusterOfLine M line.1 = cluster :=
    (definition57_mem_exactClusterLines_iff M cluster line.1).mp line.2
  have hlowerCluster : definition57ExactClusterOfEdge M lower = cluster :=
    (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
      M line.1 lower hlowerLine).trans hlineCluster
  let cAtom : M.data.incidence.CAtom := ⟨atom, first.isC⟩
  have hcAtomMem : cAtom ∈ definition57ExactClusterCAtoms M cluster := by
    rw [definition57_mem_exactClusterCAtoms_iff]
    exact ⟨lower, .bottom, hlowerCluster, hserial.1⟩
  let exactAtom : Definition57ExactClusterCAtom M cluster :=
    ⟨cAtom, hcAtomMem⟩
  let branch : Definition57ExactClusterBottomBranch M cluster :=
    ⟨exactAtom, ⟨port, hportMem⟩⟩
  have hbranchLine : M.data.incidence.lineOfEdge
      (M.data.incidence.portEdge branch.2.1) = line.1 := by
    change M.data.incidence.lineOfEdge
      (M.data.incidence.portEdge port) = line.1
    exact congrArg M.data.incidence.lineOfEdge hportEdge |>.trans hlowerLine
  have hbranchForm : M.data.incidence.cSkeletonEdgeForm
      M.wellFormed.linePathWellFormed
        (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge branch.2.1)) = .nonemptyEnd := by
    change M.data.incidence.cSkeletonEdgeForm
      M.wellFormed.linePathWellFormed
        (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge port)) = .nonemptyEnd
    rw [hportEdge]
    exact first.cSkeletonEdgeForm_eq_nonemptyEnd
      M.wellFormed.linePathWellFormed line.1 hbottom
  refine ⟨branch, ⟨hbranchLine, hbranchForm⟩, ?_⟩
  intro other hother
  rcases hother with ⟨hotherLine, hotherForm⟩
  rcases M.wellFormed.linePathWellFormed.exists_serialAt_portEdge
      other.2.2 with ⟨otherUpper, hotherSerial⟩
  have hotherUpperLine : M.data.incidence.lineOfEdge otherUpper = line.1 :=
    hotherSerial.2.2.symm.trans hotherLine
  have hotherTransition :
      (M.data.incidence.portEdge other.2.1, other.1.1.1, otherUpper) ∈
        walk.transitions :=
    M.wellFormed.linePathWellFormed.mem_transitions_of_serialAt
      line.1 hbottom htop walk hnodupAtoms hedges hotherLine
        hotherUpperLine hotherSerial
  rcases cTransition_first_or_cSkeletonBond
      M.wellFormed.linePathWellFormed walk hotherTransition other.1.1.2 with
    hotherFirst | hotherBond
  · have hlowerEq := (first.unique hotherFirst).1
    apply bottomBranch_eq_of_portEdge_eq M cluster
    change M.data.incidence.portEdge other.2.1 =
      M.data.incidence.portEdge port
    exact hlowerEq.symm.trans hportEdge.symm
  · rw [hotherForm] at hotherBond
    cases hotherBond

/-- A bond's upper bottom branch is characterized by the literal maximal
O-segment identity of that post-deletion bond. -/
private def IsUpperBottomBranchOfBond
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster)
    (branch : Definition57ExactClusterBottomBranch M cluster) : Prop :=
  M.data.incidence.maximalOvSegmentOf
      (M.data.incidence.portEdge branch.2.1) = bond.1.1

/-- Every exact-cluster post-deletion bond has one and only one literal
bottom branch at its upper retained C-endpoint. -/
private theorem existsUnique_upperBottomBranchOfBond
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    ∃! branch : Definition57ExactClusterBottomBranch M cluster,
      IsUpperBottomBranchOfBond M cluster bond branch := by
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed bond.1.1
  let exactAtom :=
    definition57ExactClusterBondUpperEndpoint M cluster bond
  have hatomMem : exactAtom.1 ∈
      M.data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom := by
    exact definition57ExactBondUpperCAtom_mem
      M.wellFormed.linePathWellFormed bond.1
  have hincidence : M.data.incidence.EdgeAtAtomOnSide
      exactAtom.1.1 .bottom segment.lastEdge :=
    (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp hatomMem
  rcases (M.data.incidence.edgeAtAtomOnSide_iff
      exactAtom.1.1 .bottom segment.lastEdge).mp hincidence with
    ⟨port, hportAtom, hportSide, hportEdge⟩
  have hportMem : port ∈
      M.data.incidence.bottomPortsAt exactAtom.1.1 :=
    (M.data.incidence.mem_bottomPortsAt exactAtom.1.1 port).mpr
      ⟨hportAtom, hportSide⟩
  let branch : Definition57ExactClusterBottomBranch M cluster :=
    ⟨exactAtom, ⟨port, hportMem⟩⟩
  have hlastClass : segment.lastEdge ∈ bond.1.1.1 := by
    have : segment.lastEdge ∈ segment.edges.toFinset := by
      simpa using segment.lastEdge_mem
    simpa [segment,
      M.data.incidence.orientedCSkeletonEdge_toFinset
        M.wellFormed.linePathWellFormed bond.1.1] using this
  have hclass : M.data.incidence.maximalOvSegmentOf segment.lastEdge =
      bond.1.1 :=
    ((M.data.incidence.existsUnique_maximalOvSegment segment.lastEdge).unique
      hlastClass
      (M.data.incidence.mem_maximalOvSegmentOf segment.lastEdge)).symm
  have hbranch : IsUpperBottomBranchOfBond M cluster bond branch := by
    change M.data.incidence.maximalOvSegmentOf
      (M.data.incidence.portEdge port) = bond.1.1
    rw [hportEdge]
    exact hclass
  refine ⟨branch, hbranch, ?_⟩
  intro other hother
  have hotherIncidence : M.data.incidence.EdgeAtAtomOnSide
      other.1.1.1 .bottom (M.data.incidence.portEdge other.2.1) :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge other.2.2
  have hotherClassMem : M.data.incidence.portEdge other.2.1 ∈ bond.1.1.1 := by
    rw [← hother]
    exact M.data.incidence.mem_maximalOvSegmentOf
      (M.data.incidence.portEdge other.2.1)
  have hotherSegmentMem : M.data.incidence.portEdge other.2.1 ∈
      segment.edges := by
    have : M.data.incidence.portEdge other.2.1 ∈
        segment.edges.toFinset := by
      rw [M.data.incidence.orientedCSkeletonEdge_toFinset
        M.wellFormed.linePathWellFormed bond.1.1]
      exact hotherClassMem
    simpa using this
  have hotherLast : M.data.incidence.portEdge other.2.1 =
      segment.lastEdge :=
    ovSegment_eq_lastEdge_of_cAtom_bottom_incidence
      M.wellFormed.linePathWellFormed segment other.1.1
        hotherSegmentMem hotherIncidence
  apply bottomBranch_eq_of_portEdge_eq M cluster
  change M.data.incidence.portEdge other.2.1 =
    M.data.incidence.portEdge port
  exact hotherLast.trans hportEdge.symm

private noncomputable def firstBottomBranchOfLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster) :
    Definition57ExactClusterBottomBranch M cluster :=
  Classical.choose (existsUnique_firstBottomBranchOfLine
    M cluster hcluster line)

private theorem firstBottomBranchOfLine_spec
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster) :
    IsFirstBottomBranchOfLine M cluster line
      (firstBottomBranchOfLine M cluster hcluster line) :=
  (Classical.choose_spec (existsUnique_firstBottomBranchOfLine
    M cluster hcluster line)).1

private noncomputable def upperBottomBranchOfBond
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    Definition57ExactClusterBottomBranch M cluster :=
  Classical.choose (existsUnique_upperBottomBranchOfBond M cluster bond)

private theorem upperBottomBranchOfBond_spec
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    IsUpperBottomBranchOfBond M cluster bond
      (upperBottomBranchOfBond M cluster bond) :=
  (Classical.choose_spec (existsUnique_upperBottomBranchOfBond
    M cluster bond)).1

/-- Explicit inverse branch reconstruction: use the unique upper endpoint
branch of a bond, or the unique traversal-first branch of a particle line. -/
private noncomputable def unclassifyBottomBranch
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty) :
    Definition57ExactClusterBond M cluster ⊕
        Definition57ExactClusterParticleLine M cluster →
      Definition57ExactClusterBottomBranch M cluster
  | .inl bond => upperBottomBranchOfBond M cluster bond
  | .inr line => firstBottomBranchOfLine M cluster hcluster line

private theorem classify_upperBottomBranchOfBond
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    classifyBottomBranch M cluster
        (upperBottomBranchOfBond M cluster bond) = .inl bond := by
  let branch := upperBottomBranchOfBond M cluster bond
  have hclass : M.data.incidence.maximalOvSegmentOf
      (M.data.incidence.portEdge branch.2.1) = bond.1.1 :=
    upperBottomBranchOfBond_spec M cluster bond
  unfold classifyBottomBranch
  dsimp only
  split
  next hbond =>
    apply congrArg Sum.inl
    apply Subtype.ext
    apply Subtype.ext
    exact hclass
  next hnot =>
    exact False.elim (hnot (by rw [hclass]; exact bond.1.2))

private theorem classify_firstBottomBranchOfLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (line : Definition57ExactClusterParticleLine M cluster) :
    classifyBottomBranch M cluster
        (firstBottomBranchOfLine M cluster hcluster line) = .inr line := by
  let branch := firstBottomBranchOfLine M cluster hcluster line
  have hspec : IsFirstBottomBranchOfLine M cluster line branch :=
    firstBottomBranchOfLine_spec M cluster hcluster line
  unfold classifyBottomBranch
  dsimp only
  split
  next hbond =>
    exact False.elim (by rw [hspec.2] at hbond; cases hbond)
  next hnot =>
    apply congrArg Sum.inr
    apply Subtype.ext
    exact hspec.1

private theorem classify_unclassifyBottomBranch
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (classified : Definition57ExactClusterBond M cluster ⊕
      Definition57ExactClusterParticleLine M cluster) :
    classifyBottomBranch M cluster
        (unclassifyBottomBranch M cluster hcluster classified) = classified := by
  cases classified with
  | inl bond =>
      change classifyBottomBranch M cluster
        (upperBottomBranchOfBond M cluster bond) = .inl bond
      exact classify_upperBottomBranchOfBond M cluster bond
  | inr line =>
      change classifyBottomBranch M cluster
        (firstBottomBranchOfLine M cluster hcluster line) = .inr line
      exact classify_firstBottomBranchOfLine M cluster hcluster line

private theorem unclassify_classifyBottomBranch
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty)
    (branch : Definition57ExactClusterBottomBranch M cluster) :
    unclassifyBottomBranch M cluster hcluster
        (classifyBottomBranch M cluster branch) = branch := by
  unfold classifyBottomBranch
  dsimp only
  split
  next hbond =>
    let bond : Definition57ExactClusterBond M cluster :=
      ⟨⟨M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge branch.2.1), hbond⟩,
        maximalSegmentFirstEdge_owner_eq_cluster M cluster branch⟩
    change upperBottomBranchOfBond M cluster bond = branch
    apply Eq.symm
    exact (Classical.choose_spec
      (existsUnique_upperBottomBranchOfBond M cluster bond)).2 branch rfl
  next hnot =>
    let line : Definition57ExactClusterParticleLine M cluster :=
      ⟨M.data.incidence.lineOfEdge
          (M.data.incidence.portEdge branch.2.1), by
        rw [definition57_mem_exactClusterLines_iff]
        exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
          M (M.data.incidence.lineOfEdge
            (M.data.incidence.portEdge branch.2.1))
          (M.data.incidence.portEdge branch.2.1) rfl).symm.trans
            (exactClusterOfPortEdge_eq_cluster M cluster branch)⟩
    change firstBottomBranchOfLine M cluster hcluster line = branch
    have hform : M.data.incidence.cSkeletonEdgeForm
        M.wellFormed.linePathWellFormed
          (M.data.incidence.maximalOvSegmentOf
            (M.data.incidence.portEdge branch.2.1)) = .nonemptyEnd := by
      rcases bottomBranch_cSkeletonEdgeForm_eq_bond_or_nonemptyEnd
          M cluster branch with hbond' | hend
      · exact False.elim (hnot hbond')
      · exact hend
    have hfirst : IsFirstBottomBranchOfLine M cluster line branch :=
      ⟨rfl, hform⟩
    apply Eq.symm
    exact (Classical.choose_spec
      (existsUnique_firstBottomBranchOfLine M cluster hcluster line)).2
        branch hfirst

/-- The requested literal physical equivalence.  No finite-cardinality
equivalence is used: both maps retain actual ports, maximal O-segments,
post-deletion bonds, particle lines, and the certified traversal order. -/
noncomputable def definition57ExactClusterBottomBranchEquiv
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hcluster : (definition57ExactClusterCAtoms M cluster).Nonempty) :
    Definition57ExactClusterBottomBranch M cluster ≃
      Definition57ExactClusterBond M cluster ⊕
        Definition57ExactClusterParticleLine M cluster where
  toFun := classifyBottomBranch M cluster
  invFun := unclassifyBottomBranch M cluster hcluster
  left_inv := unclassify_classifyBottomBranch M cluster hcluster
  right_inv := classify_unclassifyBottomBranch M cluster hcluster

/-- The literal equivalence closes the previously conditional local
C-atom/particle/recollision estimate without adding any further premise. -/
theorem definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
      definition57ExactClusterParticleNumber M cluster +
        (definition57ExactClusterRecollisionNumber M cluster).toNat := by
  exact
    definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat_of_nonempty_bottomBranchEquiv
      M cluster fun hcluster ↦
        ⟨definition57ExactClusterBottomBranchEquiv M cluster hcluster⟩

end

end Boltzmann.HardSphere
