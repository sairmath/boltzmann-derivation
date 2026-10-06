module

public import Boltzmann.Molecule.Cutting.Section15StrongFixedPorts
public import Boltzmann.Molecule.Cutting.Section15PrimitiveFirstCut
public import Boltzmann.Molecule.Cutting.Section15LocalFreeFullness

/-!
# The literal strong-pair test already gives a full first pair

Source: Definition 12.4(ii), page 132, and the first paragraph of the
Proposition 15.1 proof, page 185. In the actual first free output, fixing
the two specified originally free ends gives a 33A. At each atom of that
33A the unique fixed port is therefore newly fixed, so no original fixed
port exists in this output. This proves its local fullness and good-44
property without assuming that the ambient molecule is full.

The original edge identities, actual cut reader and support are unchanged.
Any retained original empty ends are neither erased nor classified here.
This removes only the first-output fullness premise. Original fixed ends
elsewhere can still violate the remainder MONO invariant; neither their
absence nor an unrestricted Proposition 15.1 cutting sequence is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

private theorem full_of_fixFreeEnds_thirtyThree
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (p q : M.Port) (different : M.portAtom p ≠ M.portAtom q)
    (pFree : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (qFree : M.edgeForm (M.portEdge q) = .nonemptyEnd .free)
    (shape : (M.section15FixFreeEnds {M.portEdge p, M.portEdge q}).PieceIsThirtyThree
      Finset.univ Finset.univ) : M.IsFull := by
  let R := M.section15FixFreeEnds {M.portEdge p, M.portEdge q}
  have rTop : R.AtomsHaveTwoTopPorts := top
  have rBottom : R.AtomsHaveTwoBottomPorts := bottom
  have form (r : M.Port) : R.piecePortForm Finset.univ Finset.univ r =
      R.edgeForm (R.portEdge r) :=
    R.piecePortForm_of_inside (R.segmentIntact_univ _) (R.segmentIntact_univ _)
  have shapeCopy := shape
  obtain ⟨a, b, _, allAtoms, _⟩ := shapeCopy
  change M.Atom at a b
  change (Finset.univ : Finset M.Atom) = {a, b} at allAtoms
  have allPair : (Finset.univ : Finset M.Atom) = {M.portAtom p, M.portAtom q} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    calc
      (Finset.univ : Finset M.Atom).card ≤ 2 := by
        rw [allAtoms]
        exact Finset.card_le_two
      _ = ({M.portAtom p, M.portAtom q} : Finset M.Atom).card :=
        (Finset.card_pair different).symm
  have noFixed (r : M.Port) : M.edgeForm (M.portEdge r) ≠ .nonemptyEnd .fixed := by
    intro originalFixed
    have rFixed : r ∈ R.fixedPiecePortsAt Finset.univ Finset.univ (M.portAtom r) := by
      apply (R.mem_fixedPiecePortsAt _ _ _ _).mpr
      refine ⟨rfl, ?_⟩
      rw [form]
      simp only [R, RawIncidence.section15FixFreeEnds, originalFixed, ite_self]
    have degree := R.pieceDegree_eq_three_of_pieceIsThirtyThree shape
      (M.portAtom r) (Finset.mem_univ _)
    obtain ⟨unique, uniqueFixed⟩ :=
      RawIncidence.section15_degree_three_unique_fixed_port rTop rBottom degree
    have rUnique : r = unique := Finset.mem_singleton.mp (uniqueFixed ▸ rFixed)
    have cases := Finset.mem_univ (M.portAtom r)
    rw [allPair] at cases
    rcases Finset.mem_insert.mp cases with atP | atQ
    · have pFixed : p ∈ R.fixedPiecePortsAt Finset.univ Finset.univ (M.portAtom r) := by
        apply (R.mem_fixedPiecePortsAt _ _ _ _).mpr
        refine ⟨atP.symm, ?_⟩
        rw [form]
        change (M.section15FixFreeEnds {M.portEdge p, M.portEdge q}).edgeForm
          (M.portEdge p) = .nonemptyEnd .fixed
        exact M.section15FixFreeEnds_selected (by simp) pFree
      have pUnique := Finset.mem_singleton.mp (uniqueFixed ▸ pFixed)
      rw [rUnique.trans pUnique.symm, pFree] at originalFixed
      contradiction
    · have qFixed : q ∈ R.fixedPiecePortsAt Finset.univ Finset.univ (M.portAtom r) := by
        apply (R.mem_fixedPiecePortsAt _ _ _ _).mpr
        refine ⟨(Finset.mem_singleton.mp atQ).symm, ?_⟩
        rw [form]
        change (M.section15FixFreeEnds {M.portEdge p, M.portEdge q}).edgeForm
          (M.portEdge q) = .nonemptyEnd .fixed
        exact M.section15FixFreeEnds_selected (by simp) qFree
      have qUnique := Finset.mem_singleton.mp (uniqueFixed ▸ qFixed)
      rw [rUnique.trans qUnique.symm, qFree] at originalFixed
      contradiction
  apply M.isFull_iff_no_fixedEnd.mpr
  intro edge fixed
  have arity := path.nonemptyEndArity edge .fixed fixed
  obtain ⟨r, member⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge edge).card)
  exact noFixed r (((M.mem_portsOfEdge edge r).mp member).symm ▸ fixed)

namespace MoleculeData

/-- Definition 12.4(ii) forces the actual FIRST free pair to have no
fixed ends, even when other original atoms have fixed ends. -/
theorem section15NonfullStrongPair_first_full (data : MoleculeData)
    (wf : data.WellFormed) {a b : data.incidence.Atom} (different : a ≠ b)
    (ends : data.Section15StrongPairEnds wf a b) :
    (data.toyCutOutput wf {a, b} true).incidence.IsFull := by
  let output := data.toyCutOutput wf {a, b} true
  have outWF := data.toyCutOutput_wellFormed wf {a, b} true
  apply full_of_fixFreeEnds_thirtyThree output.incidence outWF.linePathWellFormed
    outWF.atomsHaveTwoTopPorts outWF.atomsHaveTwoBottomPorts ends.1.1 ends.1.2
  · intro equal
    exact different (ends.2.1.symm.trans
      ((congrArg (fun atom => (data.toyCutOutputAtoms wf {a, b} true atom).1) equal).trans
        ends.2.2.1))
  · exact ends.2.2.2.1
  · exact ends.2.2.2.2.1
  · exact ends.2.2.2.2.2.1

/-- Local source endpoint eligibility, not ambient fullness, gives the
actual first pair's forty-four shape. -/
theorem section15NonfullStrongPair_first_fortyFour (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) {a b : data.incidence.Atom}
    (adjacent : data.incidence.BondAdjacent a b)
    (ends : data.Section15StrongPairEnds wf a b) :
    (data.toyCutOutput wf {a, b} true).incidence.PieceIsFortyFour
      Finset.univ Finset.univ := by
  let M := data.incidence
  have different : a ≠ b := by
    rcases adjacent with parent | parent
    · exact wf.parentAcyclic.parent_ne parent
    · exact (wf.parentAcyclic.parent_ne parent).symm
  have localFull := data.section15NonfullStrongPair_first_full wf different ends
  have noFixed := (data.section15FreeOutput_full_iff wf {a, b}).mp localFull
  have degree (n : M.Atom) (member : n ∈ ({a, b} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {a, b} n = 4 := by
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed (M.isRegular_of_isCMolecule allC) member]
    have empty : M.fixedPortsIn Finset.univ n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p fixed
      obtain ⟨atN, form⟩ := (M.mem_fixedPortsIn _ _ _).mp fixed
      rw [M.portForm_univ] at form
      exact noFixed p (atN.symm ▸ member) form
    have count := M.degreeIn_add_card_fixedPortsIn
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts Finset.univ n
    simpa only [empty, Finset.card_empty, Nat.add_zero] using count
  have shapes := M.section15Trans_actual_free_shapes Finset.univ
    M.toyCutInitialStateMap wf.linePathWellFormed allC wf {a, b} (Finset.subset_univ _)
  rw [data.toyCutInitialStateSelection_eq] at shapes
  exact shapes.2.2.2.2.mpr ⟨a, b, different, rfl,
    M.toy_pieceBondBetween_of_adjacent wf.linePathWellFormed wf.parentAcyclic allC
      (Finset.mem_univ _) (Finset.mem_univ _) adjacent,
    degree a (by simp), degree b (by simp)⟩

/-- Both original strong-degeneracy inequalities certify the SAME first
actual output and reader image as good44, without ambient fullness. -/
theorem section15NonfullStrongPair_first_goodFortyFour (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
    (data.toyCutOutput wf {a, b} true).incidence.Section15GoodFortyFour d epsilon
      (data.toyCutOutputReader wf {a, b} true d '' support) := by
  obtain ⟨_, adjacent, ends, restricted⟩ := strong
  have different : a ≠ b := by
    rcases adjacent with parent | parent
    · exact wf.parentAcyclic.parent_ne parent
    · exact (wf.parentAcyclic.parent_ne parent).symm
  refine ⟨data.section15NonfullStrongPair_first_fortyFour wf allC adjacent ends,
    ends.1.1, ends.1.2, ?_, ends.2.2.2.1, ends.2.2.2.2.1, ends.2.2.2.2.2, ?_, ?_⟩
  · intro equal
    exact different (ends.2.1.symm.trans
      ((congrArg (fun atom => (data.toyCutOutputAtoms wf {a, b} true atom).1) equal).trans
        ends.2.2.1))
  · rintro _ ⟨original, member, rfl⟩
    exact (restricted member).1
  · rintro _ ⟨original, member, rfl⟩
    exact (restricted member).2

end MoleculeData
end
end Boltzmann.Molecule
