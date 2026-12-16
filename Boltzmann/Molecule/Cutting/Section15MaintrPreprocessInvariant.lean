module

public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocess
public import Boltzmann.Molecule.Cutting.Section15TransInvariant

/-!
# Section 15: genuine port invariant of MAINTR preprocessing

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1), and proof of
Proposition 15.10, pages 184--185. The surviving base never acquires a bottom
fixed end: the original upper seed has no parent in the base, and a degree-two
cleanup atom with two nonfixed bottom ports has no surviving parent. The
pre-state witness for every recorded cleanup atom retains the exact carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Cutting the original upper seed preserves the base's no-bottom-fixed
end property, derived from fullness and the actual transversal order. -/
theorem section15MaintrPreprocess_initial_noBottom
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.NoCBottomFixedEndIn (Finset.univ \ M.section15XPlusZero orientation A)
      (A ∩ (Finset.univ \ M.section15XPlusZero orientation A)) := by
  have initial : M.NoCBottomFixedEndIn Finset.univ A := by
    intro p _ _ _
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp full _
  have result := M.section15Trans_noBottom_cut_set path acyclic allC
    (Finset.subset_univ A) initial
    (C := M.section15XPlusZero orientation A)
    (by
      intro n hn q hq
      exact w.base_not_parent q (Finset.mem_sdiff.mp hq).1 n
        (M.section15Trans_partner_mem_plus orientation w hn))
  have region : A ∩ (Finset.univ \ M.section15XPlusZero orientation A) =
      A \ M.section15XPlusZero orientation A := by ext a; simp
  rw [region]
  exact result

/-- One actual degree-two cut preserves the no-bottom invariant; no parent
closure or degree conclusion is supplied as an additional premise. -/
theorem section15MaintrPreprocess_noBottom_step
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ A ∩ S) (degree : M.degreeIn S n = 2) :
    M.NoCBottomFixedEndIn (S \ {n}) (A ∩ (S \ {n})) := by
  have result := M.section15Trans_noBottom_cut_set path acyclic allC
    Finset.inter_subset_right noBottom (C := {n}) (by
      intro a ha q hq
      have equal : a = n := Finset.mem_singleton.mp ha
      subst a
      exact M.section15Trans_degreeTwo_no_live_parent path acyclic allC bottom
        noBottom member (Finset.mem_inter.mp member).2 degree
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2)
  have region : A ∩ (S \ {n}) = (A ∩ S) \ {n} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [region]
  exact result

theorem Section15MaintrDegreeTwoRun.noBottom
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T)
    (noBottom : M.NoCBottomFixedEndIn S (A ∩ S)) :
    M.NoCBottomFixedEndIn T (A ∩ T) := by
  induction run with
  | nil => exact noBottom
  | cons member degree _ ih =>
      exact ih (M.section15MaintrPreprocess_noBottom_step path acyclic allC bottom
        noBottom member degree)

/-- Every recorded removed atom has an actual pre-cut carrier and degree
two there, with no bottom fixed end and with only earlier recorded atoms
missing from the initial cleanup carrier. -/
theorem Section15MaintrDegreeTwoRun.cut_witness
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T)
    (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ cuts) :
    ∃ R : Finset M.Atom, R ⊆ S ∧ n ∈ A ∩ R ∧ M.degreeIn R n = 2 ∧
      M.NoCBottomFixedEndIn R (A ∩ R) ∧ S \ R ⊆ cuts.toFinset := by
  induction run with
  | nil => simp at member
  | @cons S T a rest selected degree tail ih =>
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨S, Finset.Subset.refl _, selected, degree, noBottom, ?_⟩
        simp
      · obtain ⟨R, subset, inR, degreeR, noBottomR, removed⟩ := ih
          (M.section15MaintrPreprocess_noBottom_step path acyclic allC bottom
            noBottom selected degree) member
        refine ⟨R, subset.trans Finset.sdiff_subset, inR, degreeR, noBottomR, ?_⟩
        intro q hq
        rw [List.toFinset_cons]
        by_cases equal : q = a
        · exact equal ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          exact removed (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
              by simpa only [Finset.mem_singleton] using equal⟩,
              (Finset.mem_sdiff.mp hq).2⟩)

/-- The terminal preprocessing base retains no bottom fixed end. -/
theorem section15MaintrPreprocess_noBottom
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.NoCBottomFixedEndIn (M.section15MaintrPreprocess orientation A).2
      (A ∩ (M.section15MaintrPreprocess orientation A).2) :=
  (M.section15MaintrPreprocess_spec orientation A).1.noBottom path acyclic allC bottom
    (M.section15MaintrPreprocess_initial_noBottom path acyclic allC full orientation w)

/-- Every surviving base atom is genuinely degree three or four in the
full current carrier. This is derived from the port invariant and terminal
cleanup condition, not stored in the algorithm state. -/
theorem section15MaintrPreprocess_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {n : M.Atom} (member : n ∈ A ∩ (M.section15MaintrPreprocess orientation A).2) :
    M.degreeIn (M.section15MaintrPreprocess orientation A).2 n = 3 ∨
      M.degreeIn (M.section15MaintrPreprocess orientation A).2 n = 4 := by
  have lower := M.toy_two_le_degree_noBottom_at allC bottom
    (M.section15MaintrPreprocess_noBottom path acyclic allC full bottom orientation w) member
  have upper := M.degreeIn_add_card_fixedPortsIn top bottom
    (M.section15MaintrPreprocess orientation A).2 n
  have terminal := (M.section15MaintrPreprocess_spec orientation A).2 n member
  omega

/-- Every cleanup cut is the literal elementary `{2}` shape, including
the same-top-side fixed-end condition in Definition 9.1. -/
theorem section15MaintrPreprocess_two_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    {A S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ A ∩ S) (degree : M.degreeIn S n = 2) :
    M.PieceIsTwo S {n} := by
  refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic
    (M.isRegular_of_isCMolecule allC) (Finset.mem_inter.mp member).2 degree ?_⟩
  intro _
  refine ⟨.top, ?_⟩
  intro p atom fixed
  cases side : M.portSide p with
  | top => rfl
  | bottom => exact False.elim (noBottom p (atom ▸ member) (allC _) side fixed)

end

end Boltzmann.Molecule.RawIncidence
