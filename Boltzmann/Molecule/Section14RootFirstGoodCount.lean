module

public import Boltzmann.Molecule.Section14FirstPairReferences
public import Boltzmann.Molecule.Section14ReferenceNearFar

/-!
# Root-first first-pair data produce the actual two-case good count

Instantiate both reference producers and the Definition 9.4 split on the
copied regular-contact support. This assembly keeps the given record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration RawIncidence
noncomputable section

/-- The literal root-first record and its first pair supply both splitting
edges and a positive good count on the actual copied contact support. -/
theorem incidence_root_first_good_count {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (rootPort : M.Port) (atRoot : M.portEdge rootPort = root.1.1) (rootTop : M.portSide rootPort = .top)
    (R : (incidence root).proposition1217Run)
    {before after : List (Finset (incidence root).Atom × Finset (incidence root).Atom)}
    {current : DownState (incidence root)} {A : Finset (incidence root).Atom}
    (steps : R.steps = ((Finset.univ, {M.portAtom rootPort}) :: before) ++ (current.remaining, A) :: after)
    (run : (incidence root).proposition133DownRecordedRun (incidence root).initialDownState
      ((Finset.univ, {M.portAtom rootPort}) :: before) current)
    (threes : ∀ entry ∈ (Finset.univ, {M.portAtom rootPort}) :: before,
      (incidence root).PieceIsThree entry.1 entry.2)
    (rootRemoved : M.portAtom rootPort ∉ current.remaining)
    (pair : (incidence root).PieceIsThirtyThreeA current.remaining A)
    {d : ℕ} (epsilon : ℝ) (original : M.Definition73AtomBranchPresentationFamily) :
    let output := incidence root
    let support : Set (Definition94Variables d output) := stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ first second : output.Edge,
      ∀ (links : InitialLinkData output) (layers : LayerData output) (index : Fin 2),
        let ctx : GoodnessContext d output := ⟨epsilon,
          support ∩ nearFarCases d output epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (output.section14RecordedPieces R.steps) := by
  intro output support
  have outputPath := incidence_linePathWellFormed root path acyclic
  have outputAcyclic := incidence_parentAcyclic root acyclic
  have regular := incidence_isRegular root path uniqueFixed
  obtain ⟨n1, n2, different, atoms, _bond, degree1, degree2⟩ := pair.1
  have pairMember : (current.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have inside := R.piece_subset (current.remaining, A) pairMember
  have fixed (atom : output.Atom) (member : atom ∈ A) (degree : output.pieceDegree current.remaining A atom = 3) :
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
  obtain ⟨first, second, notSame, phases⟩ := incidence_first_pair_references root path acyclic uniqueFixed noTwo
    rootPort atRoot rootTop run threes rootRemoved different pair' owner1 owner2 alive1 alive2 form1 form2
  refine ⟨output.portEdge first.port, output.portEdge second.port, ?_⟩
  intro links layers index ctx
  have copiedPhases : ∀ z ∈ support,
      z.1 (output.portEdge first.port) = z.1 (output.portEdge f1) ∧
      z.1 (output.portEdge second.port) = z.1 (output.portEdge f2) := by
    rintro z ⟨state, contact, rfl⟩
    exact phases d epsilon original state contact
  have good := output.section14_reference_near_far outputPath outputAcyclic regular top bottom different pair'
    owner1 owner2 form1 form2 first second notSame epsilon support
    (fun z hz => (copiedPhases z hz).1) (fun z hz => (copiedPhases z hz).2) links layers index (after := after)
  change 1 ≤ ctx.goodCount (output.section14RecordedPieces _) at good
  have recorded : R.steps = ((Finset.univ, {M.portAtom rootPort}) :: before) ++
      (current.remaining, {n1, n2}) :: after := by simpa only [atoms] using steps
  rwa [← recorded] at good

end
end Boltzmann.Molecule.Section14RootSegment
