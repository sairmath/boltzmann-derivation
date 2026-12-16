module

public import Boltzmann.Molecule.Section14GainPackage
public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyedError
public import Boltzmann.Molecule.Section14TErrorZeroDownCounts
public import Boltzmann.Molecule.Section14FixedTopRegularizedPeel

/-!
# The single-run gain package of a `rho > 0` single-root molecule (node B6b)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 (printed pp. 176--177), the
error case "if not, then `rho(M) = 1` ... We then apply DOWN to `M`, so we get
`#{33B} = #{4} = #{44} = 0`, and `#{33A} ≥ 1` by Proposition 12.2 (3).
Moreover, the two fixed ends of this `{33A}` molecule cannot both belong to the
ov-segment containing `e_tr` ... This then leads to at least one good
molecule, by repeating the proof of Proposition 12.2 (4)."

For ANY single-root, connected, link-free molecule with NoTwo and positive
`rho` (in use: a `T^err` representative over a `rho = 0` source), the
root-first DOWN run of its Point 4 regularized molecule is ONE gain block:

* the run `R` (`section14RegularizedData_noTwo_root_first_pair`) cuts the root
  singleton first, then three-pieces, then its first `{33A}` pair `{n1, n2}`;
* the pair's two fixed ports have earlier free references on distinct maximal
  ov-segments (`Section14RootSegment.incidence_first_pair_references`), stated on
  the prefix and extended here to the whole run;
* the references agree in phase with the fixed ports on the copied regular
  contact support: this is the phase-form witness (one fixed port may be the
  Point 4 initial fixed copy, whose reference is the root piece);
* the run has no `{4}`, `{33B}` or `{44}` piece, and each near/far side has a
  good piece (`section14_reference_near_far`).

`section14_single_run_gain_package` packages these as a
`Section14GainPackage` with `I = Unit` and one block, and exports
`#{2} + #{33A} = rho` on its tally (identity (12.1) on the recorded run,
`Section14TErrorZeroDownCounts`). The fixed-top peel certificate of node B4
enters as the explicit argument `peelOfShape` (every `{2}`, `{3}` or `{33A}`
step of the regularized molecule is a peel step), pending B4's general lemma.
No estimate is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration RawIncidence
noncomputable section

private theorem regularized_recorded_excluded
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (R : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition1217Run)
    {fin : RawIncidence.DownState (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence}
    (recorded : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition133DownRecordedRun
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.initialDownState R.steps fin) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∀ entry ∈ R.steps, ¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ output.PieceIsFour entry.1 entry.2 ∧ ¬ output.PieceIsFortyFour entry.1 entry.2 := by
  intro output entry member
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  obtain ⟨current, next, state, occurs⟩ := RawIncidence.section14_recorded_down_occurs recorded entry member
  have excluded := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
  have shapes := output.d122a_downRun_pieceShape
    (Section14RootSegment.incidence_linePathWellFormed root
      boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic)
    (Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks)
    boundary.wellFormed.atomsHaveTwoTopPorts boundary.wellFormed.atomsHaveTwoBottomPorts
    (M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks noTwo)
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1 occurs
    (output.proposition1217_pieceIsElementary_nonempty (R.elementary entry member))
  rw [state] at excluded shapes
  exact ⟨shapes.2.2.2, excluded, shapes.2.2.1⟩

/-- A free reference on a prefix of the steps is a free reference on any
extension of the steps: the literal row, creator and port are unchanged. -/
def section14ExtendFreeReference {N : RawIncidence} {pre : List (Finset N.Atom × Finset N.Atom)}
    (ref : Section14FreeReference N pre) (suffix : List (Finset N.Atom × Finset N.Atom))
    {steps : List (Finset N.Atom × Finset N.Atom)} (split : steps = pre ++ suffix) :
    Section14FreeReference N steps where
  before := ref.before
  remaining := ref.remaining
  creator := ref.creator
  after := ref.after ++ suffix
  port := ref.port
  record := by
    rw [split]
    calc pre ++ suffix = (ref.before ++ (ref.remaining, {ref.creator}) :: ref.after) ++ suffix :=
          congrArg (· ++ suffix) ref.record
      _ = _ := by simp only [List.append_assoc, List.cons_append]
  three := ref.three
  owner := ref.owner
  free := ref.free
  later_nonserial := ref.later_nonserial

/-- **The root-first run is one gain block (abstract root segment).** For the
regularized molecule `data source wellFormed root noLinks` of a source with a
unique fixed top root end and NoTwo, a complete recorded root-first run whose
first `{33A}` pair follows a three-piece prefix starting at the root, with no
`{4}`, `{33B}`, `{44}` piece, is a `Section14GainPackage` with one block and
`I = Unit` on the copied regular-contact support. -/
theorem root_first_gain_package {source : MoleculeData} (wellFormed : source.WellFormed)
    (root : FixedTopEdge source.incidence) (noLinks : source.incidence.linkCount = 0)
    (uniqueFixed : ∀ edge : source.incidence.Edge,
      source.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (noTwo : source.incidence.NoTwoOvSegments)
    (rootPort : source.incidence.Port) (atRoot : source.incidence.portEdge rootPort = root.1.1)
    (rootTop : source.incidence.portSide rootPort = .top)
    (R : (incidence root).proposition1217Run) (start : R.start = Finset.univ) (finish : R.remaining = ∅)
    {before after : List (Finset (incidence root).Atom × Finset (incidence root).Atom)}
    {current : DownState (incidence root)} {A : Finset (incidence root).Atom}
    (steps : R.steps = ((Finset.univ, {source.incidence.portAtom rootPort}) :: before) ++
      (current.remaining, A) :: after)
    (run : (incidence root).proposition133DownRecordedRun (incidence root).initialDownState
      ((Finset.univ, {source.incidence.portAtom rootPort}) :: before) current)
    (threes : ∀ entry ∈ (Finset.univ, {source.incidence.portAtom rootPort}) :: before,
      (incidence root).PieceIsThree entry.1 entry.2)
    (rootRemoved : source.incidence.portAtom rootPort ∉ current.remaining)
    (pair : (incidence root).PieceIsThirtyThreeA current.remaining A)
    (excluded : ∀ entry ∈ R.steps, ¬ (incidence root).PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ (incidence root).PieceIsFour entry.1 entry.2 ∧ ¬ (incidence root).PieceIsFortyFour entry.1 entry.2)
    {fin : DownState (incidence root)}
    (recorded : (incidence root).proposition133DownRecordedRun (incidence root).initialDownState R.steps fin)
    (mono : (incidence root).MonoDownProperty (incidence root).initialDownState)
    {rho : ℤ} (sigma : (incidence root).sigmaCount Finset.univ = - rho)
    (peelOfShape : ∀ S A : Finset (incidence root).Atom,
      ((incidence root).PieceIsTwo S A ∨ (incidence root).PieceIsThree S A ∨
        (incidence root).PieceIsThirtyThreeA S A) → (incidence root).Section14FixedTopPeelStep S A)
    {d : ℕ} (epsilon : ℝ) (original : source.incidence.Definition73AtomBranchPresentationFamily) :
    let support : Set (Definition94Variables d (incidence root)) := stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ pkg : Section14GainPackage (data source wellFormed root noLinks) epsilon support Unit,
      ((pkg.tally.steps.countP fun sa =>
            decide ((data source wellFormed root noLinks).incidence.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
          ((pkg.tally.steps.countP fun sa =>
            decide ((data source wellFormed root noLinks).incidence.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) =
        rho := by
  intro support
  let output := incidence root
  have path := wellFormed.linePathWellFormed
  have acyclic := wellFormed.parentAcyclic
  have top : source.incidence.AtomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  have bottom : source.incidence.AtomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  have outputPath := incidence_linePathWellFormed root path acyclic
  have outputAcyclic := incidence_parentAcyclic root acyclic
  have regular := incidence_isRegular root path uniqueFixed
  obtain ⟨n1, n2, different, atoms, _bond, degree1, degree2⟩ := pair.1
  have pairMember : (current.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have inside := R.piece_subset (current.remaining, A) pairMember
  have fixed (atom : output.Atom) (member : atom ∈ A)
      (degree : output.pieceDegree current.remaining A atom = 3) :
      ∃ port : output.Port, output.portAtom port = atom ∧
        output.portForm current.remaining port = .nonemptyEnd .fixed := by
    have currentDegree : output.degreeIn current.remaining atom = 3 :=
      (output.pieceDegree_eq_degreeIn outputPath regular member).symm.trans degree
    have count := output.degreeIn_add_card_fixedPortsIn top bottom current.remaining atom
    obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp (by omega :
      (output.fixedPortsIn current.remaining atom).card = 1)
    apply Exists.intro port
    apply (output.mem_fixedPortsIn _ _ _).mp
    rw [singleton]; exact Finset.mem_singleton_self _
  obtain ⟨f1, owner1, form1⟩ := fixed n1 (by rw [atoms]; simp) degree1
  obtain ⟨f2, owner2, form2⟩ := fixed n2 (by rw [atoms]; simp) degree2
  have alive1 : n1 ∈ current.remaining := inside (by rw [atoms]; simp)
  have alive2 : n2 ∈ current.remaining := inside (by rw [atoms]; simp)
  have pair' : output.PieceIsThirtyThreeA current.remaining {n1, n2} := atoms ▸ pair
  obtain ⟨first, second, notSame, phases⟩ := incidence_first_pair_references root path acyclic uniqueFixed
    noTwo rootPort atRoot rootTop run threes rootRemoved different pair' owner1 owner2 alive1 alive2
    form1 form2
  have copiedPhases : ∀ z ∈ support,
      z.1 (output.portEdge first.port) = z.1 (output.portEdge f1) ∧
      z.1 (output.portEdge second.port) = z.1 (output.portEdge f2) := by
    rintro z ⟨state, contact, rfl⟩
    exact phases d epsilon original state contact
  have split : R.steps = ((Finset.univ, {source.incidence.portAtom rootPort}) :: before) ++
      (current.remaining, {n1, n2}) :: after := by
    rw [steps, atoms]
  let firstFull := section14ExtendFreeReference first ((current.remaining, {n1, n2}) :: after) split
  let secondFull := section14ExtendFreeReference second ((current.remaining, {n1, n2}) :: after) split
  let witness : Section14FirstPairPhaseWitness output R.steps firstFull.port secondFull.port support :=
    { before := (Finset.univ, {source.incidence.portAtom rootPort}) :: before
      remaining := current.remaining
      firstAtom := n1
      secondAtom := n2
      after := after
      record := split
      different := different
      shape := pair'
      firstFixed := f1
      secondFixed := f2
      firstOwner := owner1
      secondOwner := owner2
      firstForm := form1
      secondForm := form2
      firstPhase := fun z member => (copiedPhases z member).1.symm
      secondPhase := fun z member => (copiedPhases z member).2.symm }
  have shapesFact : ∀ entry ∈ R.steps, output.PieceIsTwo entry.1 entry.2 ∨
      output.PieceIsThree entry.1 entry.2 ∨ output.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry member
    have forbidden := excluded entry member
    rcases R.elementary entry member with two | three | four | thirtyThree | fortyFour
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact False.elim (forbidden.2.1 four)
    · by_cases kindA : output.PieceIsThirtyThreeA entry.1 entry.2
      · exact Or.inr (Or.inr kindA)
      · exact False.elim (forbidden.1 ⟨thirtyThree, kindA⟩)
    · exact False.elim (forbidden.2.2 fortyFour)
  let tally : output.proposition1217Tally := { toproposition1217Run := R, complete := finish }
  refine ⟨{ blockCount := 1
            blocks := fun _ => R
            tally := tally
            start := start
            record := ?_
            index := ⟨fun _ => 0, fun _ _ _ => rfl⟩
            first := fun _ => firstFull
            second := fun _ => secondFull
            notSame := fun _ => notSame
            pairs := fun _ => witness
            four := ?_
            shapes := shapesFact
            good := ?_
            peel := fun entry member => peelOfShape _ _ (shapesFact entry member) }, ?_⟩
  · change R.steps = (List.ofFn fun _ : Fin 1 => R.steps).flatten
    simp
  · change R.steps.countP (fun sa => decide (output.PieceIsFour sa.1 sa.2)) = 0
    apply List.countP_eq_zero.mpr
    intro entry member
    simpa only [decide_eq_true_eq] using (excluded entry member).2.1
  · intro _ side
    have good := output.section14_reference_near_far outputPath outputAcyclic regular top bottom different
      pair' owner1 owner2 form1 form2 first second notSame epsilon support
      (fun z member => (copiedPhases z member).1) (fun z member => (copiedPhases z member).2)
      (data source wellFormed root noLinks).links (data source wellFormed root noLinks).layers side
      (after := after)
    rw [← split] at good
    exact good
  · have complete : output.proposition1217Remaining Finset.univ R.steps = ∅ := by
      rw [← start]
      exact finish
    have identity := output.section14_complete_recordedDown_counts outputPath outputAcyclic regular
      (incidence_noTwoOvSegments root path acyclic noTwo) top bottom recorded mono complete
    have noFour : (R.steps.countP fun sa => decide (output.PieceIsFour sa.1 sa.2)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro entry member
      simpa only [decide_eq_true_eq] using (excluded entry member).2.1
    rw [noFour, Nat.cast_zero, sub_zero, sigma, neg_neg] at identity
    exact identity

end
end Boltzmann.Molecule.Section14RootSegment

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration RawIncidence
noncomputable section

private theorem recorded_append' {M : RawIncidence} {start middle finish : RawIncidence.DownState M}
    {first second : List (Finset M.Atom × Finset M.Atom)}
    (before : M.proposition133DownRecordedRun start first middle)
    (after : M.proposition133DownRecordedRun middle second finish) :
    M.proposition133DownRecordedRun start (first ++ second) finish := by
  induction before with
  | nil _ => exact after
  | bookkeeping step empty _ ih => exact .bookkeeping step empty (ih after)
  | cut step nonempty _ ih => exact .cut step nonempty (ih after)

/-- **The single-run gain package.** A single-root, connected, link-free
molecule with NoTwo and positive `rho` has, on its Point 4 regularized molecule
and the copied regular-contact support of any presentations, a
`Section14GainPackage` with one block and `I = Unit`: its complete root-first
DOWN run. -/
theorem section14_single_run_gain_package
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ)
    (peelOfShape : ∀ S A : Finset (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom,
      ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsTwo S A ∨
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThree S A ∨
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA S A) →
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Section14FixedTopPeelStep S A)
    {d : ℕ} (epsilon : ℝ) (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ pkg : Section14GainPackage data epsilon support Unit,
      ((pkg.tally.steps.countP fun sa => decide (data.incidence.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
          ((pkg.tally.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) =
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  intro data boundary root original support
  obtain ⟨fin, current, next, R, before, after, A, start, finish, steps,
    priorRun, pairStep, suffix, pair, threes, rootRemoved⟩ :=
    section14RegularizedData_noTwo_root_first_pair M uniqueRoot connected hasAtom noLinks noTwo positive
  have boundaryNoTwo : boundary.data.incidence.NoTwoOvSegments := by
    intro a b distinct first second firstA firstB secondA secondB
    change M.data.incidence.SameMaximalOvSegment first second
    have oldMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
        (member : atom ∈ boundary.data.incidence.segmentAtoms edge) :
        atom ∈ M.data.incidence.segmentAtoms edge := by
      obtain ⟨port, atAtom, same⟩ := (boundary.data.incidence.mem_segmentAtoms edge atom).mp member
      exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
    exact noTwo a b distinct first second (oldMember first a firstA) (oldMember first b firstB)
      (oldMember second a secondA) (oldMember second b secondB)
  obtain ⟨rootPort, rootOwner, rootSide, rootEdge⟩ :=
    (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mp
      (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have rootOwnerBoundary : boundary.data.incidence.portAtom rootPort =
      M.section14RootAtom uniqueRoot connected hasAtom := rootOwner
  have atRoot : boundary.data.incidence.portEdge rootPort = root.1.1 :=
    rootEdge.trans (M.section14RootBoundary_root_top uniqueRoot connected hasAtom).symm
  have pairNonempty : A.Nonempty := Finset.card_pos.mp (by
    have two := data.incidence.card_eq_two_of_pieceIsThirtyThree pair.1
    omega)
  have recorded : data.incidence.proposition133DownRecordedRun data.incidence.initialDownState R.steps fin := by
    rw [steps]
    exact recorded_append' priorRun (.cut pairStep pairNonempty suffix)
  have excluded := Section14RootSegment.regularized_recorded_excluded M uniqueRoot connected hasAtom noLinks noTwo R recorded
  have rootRun : data.incidence.proposition133DownRecordedRun data.incidence.initialDownState
      ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) current := by
    rw [rootOwnerBoundary]; exact priorRun
  have rootThrees : ∀ entry ∈ (Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before,
      data.incidence.PieceIsThree entry.1 entry.2 := by rw [rootOwnerBoundary]; exact threes
  have rootAbsent : boundary.data.incidence.portAtom rootPort ∉ current.remaining := by
    rw [rootOwnerBoundary]; exact rootRemoved
  have record : R.steps = ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) ++
      (current.remaining, A) :: after := by rw [rootOwnerBoundary]; exact steps
  have mono := data.incidence.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  exact Section14RootSegment.root_first_gain_package boundary.wellFormed root noLinks
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) boundaryNoTwo
    rootPort atRoot rootSide R start finish record rootRun rootThrees rootAbsent pair excluded recorded mono
    (M.section14RegularizedData_sigmaCount uniqueRoot connected hasAtom noLinks) peelOfShape epsilon original

/-- **The single-run gain package, unconditionally.** The fixed-top peel
certificate of every `{2}`, `{3}` or `{33A}` step of the regularized molecule is
`section14RegularizedData_peelOfShape` (node B4). -/
theorem section14_single_run_gain_package_holds
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ)
    {d : ℕ} (epsilon : ℝ) (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ pkg : Section14GainPackage data epsilon support Unit,
      ((pkg.tally.steps.countP fun sa => decide (data.incidence.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
          ((pkg.tally.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) =
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ :=
  section14_single_run_gain_package M uniqueRoot connected hasAtom noLinks noTwo positive
    (M.section14RegularizedData_peelOfShape uniqueRoot connected hasAtom noLinks) epsilon presentations

end
end Boltzmann.Molecule.LabeledMolecule
