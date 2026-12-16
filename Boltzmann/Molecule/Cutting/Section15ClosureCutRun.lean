module

public import Boltzmann.Molecule.Cutting.Section15ClosureCutOrder

/-!
# Finite original-carrier runs of qualified closure cleanup

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
page 186. This run uses the explicitly qualified upper-lowest/lower-highest
order of `Section15ClosureCutOrder`; the mixed-closure global-lowest source
identification remains open. Its endpoint is the literal closure, its
measure strictly decreases, and singleton two-shapes are derived.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A run stores original removed sets through its indices. No terminal
carrier, output type, degree, or count is assumed by a step. -/
inductive Section15ClosureCutRun (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom → List M.Atom → Finset M.Atom → Prop
  | nil (C) : Section15ClosureCutRun M h A C [] C
  | cons {C D : Finset M.Atom} {n : M.Atom} {rest : List M.Atom}
      (choice : M.Section15ClosureCutChoice h A C n)
      (tail : Section15ClosureCutRun M h A (insert n C) rest D) :
      Section15ClosureCutRun M h A C (n :: rest) D

theorem Section15ClosureCutRun.final_eq {h : M.BondOrientationWellFormed}
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D) : D = C ∪ order.toFinset := by
  induction run with
  | nil => simp
  | @cons C D n rest choice tail ih =>
      rw [ih]
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto

/-- Actual recorded source pre-states, with every action an unsplit singleton. -/
def section15ClosureCutTrace (M : RawIncidence) (C : Finset M.Atom) :
    List M.Atom → List (Finset M.Atom × M.Atom)
  | [] => []
  | n :: rest => (Finset.univ \ C, n) :: M.section15ClosureCutTrace (insert n C) rest

/-- The exact original survivors of the existing action executor are the
complement of the recorded removed carrier. -/
theorem Section15ClosureCutRun.remaining_fold {h : M.BondOrientationWellFormed}
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D) :
    (order.map (ToyMainAction.upperSingle (M := M))).foldl
      (fun S op => S \ op.atoms) (Finset.univ \ C) = Finset.univ \ D := by
  induction run with
  | nil => rfl
  | @cons C D n rest choice tail ih =>
      have next : (Finset.univ \ C) \ ({n} : Finset M.Atom) = Finset.univ \ insert n C := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.mem_insert]
        tauto
      simpa only [List.map_cons, List.foldl_cons, ToyMainAction.atoms, next] using ih

/-- The original source degrees and singleton two-types follow by
induction through the constructed transversal insertion witnesses. -/
theorem Section15ClosureCutRun.piece_shapes {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (base : A ⊆ C) (w : M.Section15TransversalWitness C) :
    ∀ entry ∈ M.section15ClosureCutTrace C order,
      entry.2 ∈ entry.1 ∧ M.degreeIn entry.1 entry.2 = 2 ∧ M.PieceIsTwo entry.1 {entry.2} := by
  induction run with
  | nil => simp [section15ClosureCutTrace]
  | @cons C D n rest choice tail ih =>
      have active := choice.active base
      have outside := ((M.mem_section15XZero h C n).mp active).1
      have shape := M.section15ClosureCut_pieceIsTwo h path acyclic allC full top bottom w active
      have next := ih (base.trans (Finset.subset_insert n C))
        (w.insertActivated h top bottom active)
      intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨by simp [outside], shape⟩
      · exact next entry later

/-- Exact number of fresh original atoms removed, not a surrogate measure. -/
theorem Section15ClosureCutRun.card_eq {h : M.BondOrientationWellFormed}
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D) (base : A ⊆ C) :
    D.card = C.card + order.length := by
  induction run with
  | nil => simp
  | @cons C D n rest choice tail ih =>
      have outside := ((M.mem_section15XZero h C n).mp (choice.active base)).1
      have later := ih (base.trans (Finset.subset_insert n C))
      rw [Finset.card_insert_of_notMem outside] at later
      simp only [List.length_cons]
      omega

/-- A terminal finite qualified run is constructed, not provided as an
output-shaped premise. The caller may begin after the already cut partner. -/
theorem section15ClosureCut_exists_run (h : M.BondOrientationWellFormed)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {A C : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (base : A ⊆ C)
    (inside : C ⊆ M.section15X h A ∪ A) :
    ∃ order, M.Section15ClosureCutRun h A C order (M.section15X h A ∪ A) := by
  generalize fuelEq : (M.section15X h A ∪ A).card - C.card = fuel
  induction fuel using Nat.strong_induction_on generalizing C with
  | _ fuel ih =>
      by_cases terminal : C = M.section15X h A ∪ A
      · subst C
        exact ⟨[], .nil _⟩
      obtain ⟨n, choice⟩ := M.section15ClosureCut_exists_choice h acyclic top bottom
        w base inside terminal
      have active := choice.active base
      obtain ⟨outside, two⟩ := (M.mem_section15XZero h C n).mp active
      have nX : n ∈ M.section15X h A := M.section15X_saturated h A
        (fun member => outside (base member)) (M.section15TwoBondsTo_mono h inside two)
      have nextInside : insert n C ⊆ M.section15X h A ∪ A :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ nX, inside⟩
      have smaller : (M.section15X h A ∪ A).card - (insert n C).card < fuel := by
        have bound := Finset.card_le_card nextInside
        rw [Finset.card_insert_of_notMem outside] at bound ⊢
        omega
      obtain ⟨rest, tail⟩ := ih _ smaller (base.trans (Finset.subset_insert n C)) nextInside rfl
      exact ⟨n :: rest, .cons choice tail⟩

/-- The exact chosen original order of the qualified cleanup. -/
def section15ClosureCutOrder (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {A C : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (base : A ⊆ C)
    (inside : C ⊆ M.section15X h A ∪ A) : List M.Atom :=
  Classical.choose (M.section15ClosureCut_exists_run h acyclic top bottom w base inside)

theorem section15ClosureCutOrder_spec (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {A C : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (base : A ⊆ C)
    (inside : C ⊆ M.section15X h A ∪ A) :
    M.Section15ClosureCutRun h A C
      (M.section15ClosureCutOrder h acyclic top bottom w base inside) (M.section15X h A ∪ A) :=
  Classical.choose_spec (M.section15ClosureCut_exists_run h acyclic top bottom w base inside)

end
end Boltzmann.Molecule.RawIncidence
