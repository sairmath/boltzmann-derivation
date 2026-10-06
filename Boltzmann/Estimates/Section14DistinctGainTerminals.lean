module

public import Boltzmann.Estimates.Section14TallyThreeTerminal
public import Boltzmann.Estimates.Section14TallyPairTerminal
public import Boltzmann.Estimates.Prop1217ActualTallyCutOrder
public import Boltzmann.Molecule.Section14FirstPairWitness

/-!
# Different physical blocks give different actual gain terminals

A near branch uses a recorded singleton Three; a far branch uses its
recorded 33A pair. Each actual terminal's atom fiber is contained in that
same selected row. The SAME tally's disjoint rows across blocks therefore
make the selected terminal family injective, retaining the cluster count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
noncomputable section

/-- One near/far gain terminal per embedded block gives exactly that many
distinct ACTUAL terminals. No native counting or injectivity premise is used. -/
theorem section14_distinct_gain_terminals
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {Q : Type*} [Fintype Q] (index : Q ↪ Fin n)
    (refs : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps)
    (first second : Q → data.incidence.Port)
    (pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps (first q) (second q))
    (branch : Q → Fin 2) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let atom := fun q => if branch q = 0 then (refs q).creator else (pairs q).firstAtom
    let chosen := fun q => terminalOfOriginalAtom tree (atom q)
    Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card Q := by
  intro tree atom chosen
  let row : Q → Finset data.incidence.Atom × Finset data.incidence.Atom := fun q => if branch q = 0 then ((refs q).remaining, {(refs q).creator})
    else ((pairs q).remaining, {(pairs q).firstAtom, (pairs q).secondAtom})
  have inBlock (q : Q) : row q ∈ (blocks (index q)).steps := by
    by_cases near : branch q = 0
    · simp only [row, near, ↓reduceIte]
      exact (congrArg (fun steps => ((refs q).remaining, {(refs q).creator}) ∈ steps)
        (refs q).record).mpr (List.mem_append_right _ List.mem_cons_self)
    · simp only [row, near, ↓reduceIte]
      exact (congrArg (fun steps => ((pairs q).remaining, {(pairs q).firstAtom, (pairs q).secondAtom}) ∈ steps)
        (pairs q).record).mpr (List.mem_append_right _ List.mem_cons_self)
  have inTally (q : Q) : row q ∈ T.steps := by
    rw [record, List.mem_flatten]
    exact ⟨(blocks (index q)).steps, List.mem_ofFn.mpr ⟨index q, rfl⟩, inBlock q⟩
  have member (q : Q) : atom q ∈ (row q).2 := by
    by_cases near : branch q = 0 <;> simp only [atom, row, near, ↓reduceIte]
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_insert_self _ _
  have labels (q : Q) (a : (terminalData tree (chosen q)).incidence.Atom) :
      terminalAtomSigmaEquiv tree ⟨chosen q, a⟩ ∈ (row q).2 := by
    by_cases near : branch q = 0
    · have entry : ((refs q).remaining, {(refs q).creator}) ∈ T.steps := by
        simpa only [row, near, ↓reduceIte] using inTally q
      have actual := section14_tally_three_terminal data wf regular T start shapes
        (refs q).remaining (refs q).creator entry (refs q).three
      have selected : chosen q = terminalOfOriginalAtom tree (refs q).creator := by
        simp only [chosen, atom, near, ↓reduceIte]
      simp only [row, near, ↓reduceIte]
      have allLabels : ∀ b : (terminalData tree (chosen q)).incidence.Atom,
          terminalAtomSigmaEquiv tree ⟨chosen q, b⟩ = (refs q).creator := by
        rw [selected]
        exact actual.2.2
      exact Finset.mem_singleton.mpr (allLabels a)
    · have entry : ((pairs q).remaining, {(pairs q).firstAtom, (pairs q).secondAtom}) ∈ T.steps := by
        simpa only [row, near, ↓reduceIte] using inTally q
      have actual := section14_tally_pair_terminal data wf regular T start shapes
        (pairs q).remaining {(pairs q).firstAtom, (pairs q).secondAtom} (pairs q).firstAtom
        (Finset.mem_insert_self _ _) entry (pairs q).shape
      have selected : chosen q = terminalOfOriginalAtom tree (pairs q).firstAtom := by
        simp only [chosen, atom, near, ↓reduceIte]
      have allLabels : ∀ b : (terminalData tree (chosen q)).incidence.Atom,
          terminalAtomSigmaEquiv tree ⟨chosen q, b⟩ ∈ ({(pairs q).firstAtom, (pairs q).secondAtom} : Finset data.incidence.Atom) := by
        rw [selected]
        exact actual.2.2.1
      simpa only [row, near, ↓reduceIte] using allLabels a
  have fiber (q : Q) (a : data.incidence.Atom) (owned : terminalOfOriginalAtom tree a = chosen q) :
      a ∈ (row q).2 := by
    obtain ⟨⟨part, localAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective a
    rw [terminalOfOriginalAtom_sigma] at owned
    subst part
    exact labels q localAtom
  have disjoint := q1217_run_pairwise_disjoint T.toproposition1217Run
  rw [record, List.pairwise_flatten] at disjoint
  have injective : Function.Injective chosen := by
    intro q r same
    by_contra different
    have indices : index q ≠ index r := fun equal => different (index.injective equal)
    have apart : Disjoint (row q).2 (row r).2 := by
      rcases lt_or_gt_of_ne indices with order | order
      · exact (List.pairwise_ofFn.mp disjoint.2 order) _ (inBlock q) _ (inBlock r)
      · exact ((List.pairwise_ofFn.mp disjoint.2 order) _ (inBlock r) _ (inBlock q)).symm
    exact Finset.disjoint_left.mp apart (fiber q (atom r) same.symm) (member r)
  refine ⟨injective, ?_⟩
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ]

end
end Boltzmann.HardSphere
