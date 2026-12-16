module

public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition812GeneralCutAnchors
public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds

/-!
# Literal free-end birth through an actual cut tree


An original nonempty free end stays free through every actual output and
has a unique terminal location. A terminal nonempty free end is either
that retained original end or was created at a concrete cut. The birth
relation records the actual affected class and exact ordered Output label,
including internal-simple-pair and endpoint summands, and retains both
actual child tags. It is not the existing fixed-copy CreatedEvent type.

The existing terminal star equivalence supplies the recursive routing
and all-tuple phase readback. A born free label reads its own original
bond through that equivalence, not an independently identified fixed-copy
anchor. No selected-C/O equations, energy inequality, global exploration
route, fullness or conditional source law is assumed. All components and
empty integrated coordinates remain; the free ends classified here are
explicitly nonempty rather than the freeEndEdges set that also includes
isolated empty ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalFreeBirth

open Classical Definition812OrderedCut
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualComponentCarrierPartition
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutAnchors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- The actual local nonfixed output label, restricted to its derived
free form. Output retains selected-down, top-boundary and internal labels. -/
abbrev CreatedFreeLabel (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection) :=
  {output : Output
      (affectedSelectedIndices wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection edgeClass)
      (affectedSelectedIndices_nonempty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass) //
    EdgeFormData.edgeForm _ _ (Sum.inl output) = .nonemptyEnd .free}

/-- Finite naming of that SAME local created free label in the whole cut. -/
def createdFreeStar (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (label : CreatedFreeLabel data wellFormed selection edgeClass) :
    Definition73StarEdge (generalCutData data wellFormed selection).incidence :=
  generalCutStarNamedEquiv wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
    ⟨Sum.inr ⟨edgeClass, Sum.inl label.val⟩, orderedOutput_not_fixed _ _ label.val⟩

/-- A created free label is genuinely free now and reads a genuine bond
of the molecule immediately before its birth, never an original end. -/
theorem createdFreeStar_form_and_original_bond
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (label : CreatedFreeLabel data wellFormed selection edgeClass) :
    (generalCutData data wellFormed selection).incidence.edgeForm
        (createdFreeStar data wellFormed selection edgeClass label).val = .nonemptyEnd .free ∧
      data.incidence.edgeForm
        (generalCutStarEdgeEquiv wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
          (createdFreeStar data wellFormed selection edgeClass label)).val = .bond := by
  constructor
  · change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection).edgeForm (generalCutEdgeNaming wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection (Sum.inr ⟨edgeClass, Sum.inl label.val⟩)) =
          .nonemptyEnd .free
    rw [generalCutRaw_edgeForm_named]
    exact label.property
  · have read := generalCutStarEdgeEquiv_affected wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass
      (⟨Sum.inl label.val, orderedOutput_not_fixed _ _ label.val⟩ :
        AffectedNonfixedCutEdge wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection edgeClass)
    exact (congrArg data.incidence.edgeForm read).trans
      (((affectedBondNonfixedEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass).symm
        ⟨Sum.inl label.val, orderedOutput_not_fixed _ _ label.val⟩).val.property)

private theorem original_free_implies_cut_free
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : Definition73StarEdge (generalCutData data wellFormed selection).incidence)
    (originalFree : data.incidence.edgeForm
      (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edge).val = .nonemptyEnd .free) :
    (generalCutData data wellFormed selection).incidence.edgeForm edge.val =
      .nonemptyEnd .free := by
  obtain ⟨carrier, rfl⟩ := (generalCutStarNamedEquiv wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection).surjective edge
  rcases carrier with ⟨untouched | ⟨edgeClass, localEdge⟩, nonfixed⟩
  · rw [generalCutStarEdgeEquiv_untouched] at originalFree
    change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection).edgeForm (generalCutEdgeNaming wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection (Sum.inl untouched)) = .nonemptyEnd .free
    rw [generalCutRaw_untouched_edgeForm]
    exact originalFree
  · rw [generalCutStarEdgeEquiv_affected wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass
      (⟨localEdge, nonfixed⟩ : AffectedNonfixedCutEdge wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass)] at originalFree
    have bond := ((affectedBondNonfixedEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass).symm ⟨localEdge, nonfixed⟩).val.property
    rw [bond] at originalFree
    cases originalFree

private theorem cut_free_original_or_created
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : Definition73StarEdge (generalCutData data wellFormed selection).incidence)
    (freeForm : (generalCutData data wellFormed selection).incidence.edgeForm edge.val =
      .nonemptyEnd .free) :
    data.incidence.edgeForm (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edge).val = .nonemptyEnd .free ∨
    ∃ (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
      (label : CreatedFreeLabel data wellFormed selection edgeClass),
      edge = createdFreeStar data wellFormed selection edgeClass label := by
  obtain ⟨carrier, rfl⟩ := (generalCutStarNamedEquiv wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection).surjective edge
  rcases carrier with ⟨untouched | ⟨edgeClass, localEdge⟩, nonfixed⟩
  · left
    rw [generalCutStarEdgeEquiv_untouched]
    change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection).edgeForm (generalCutEdgeNaming wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection (Sum.inl untouched)) = .nonemptyEnd .free at freeForm
    rw [generalCutRaw_untouched_edgeForm] at freeForm
    exact freeForm
  · rcases localEdge with output | copied
    · right
      change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection).edgeForm (generalCutEdgeNaming wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection (Sum.inr ⟨edgeClass, Sum.inl output⟩)) =
            .nonemptyEnd .free at freeForm
      rw [generalCutRaw_edgeForm_named] at freeForm
      exact ⟨edgeClass, ⟨output, freeForm⟩, rfl⟩
    · exact False.elim (nonfixed rfl)

private theorem output_star_form (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (generalCutData data wellFormed selection).incidence.edgeForm
      (generalCutOutputStarSumEquiv data wellFormed selection edge).val =
      match edge with
      | Sum.inl edge => (generalCutOutputData data wellFormed selection true).incidence.edgeForm edge.val
      | Sum.inr edge => (generalCutOutputData data wellFormed selection false).incidence.edgeForm edge.val := by
  cases edge with
  | inl edge => rw [generalCutOutputStarSumEquiv_inl_val, generalCutOutputEdgeEquiv_edgeForm]
  | inr edge => rw [generalCutOutputStarSumEquiv_inr_val, generalCutOutputEdgeEquiv_edgeForm]

private theorem original_free_implies_terminal_free
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (located : Σ terminal : TerminalComponent tree,
        Definition73StarEdge (terminalData tree terminal).incidence),
      data.incidence.edgeForm (terminalStarSigmaEquiv tree located).val = .nonemptyEnd .free →
      (terminalData tree located.1).incidence.edgeForm located.2.val = .nonemptyEnd .free := by
  induction tree with
  | leaf data wellFormed =>
      rintro ⟨terminal, edge⟩ originalFree
      have form := edgeSigmaEquiv_form data wellFormed terminal edge.val
      change data.incidence.edgeForm (starSigmaEquiv data wellFormed ⟨terminal, edge⟩).val =
        .nonemptyEnd .free at originalFree
      exact form.symm.trans originalFree
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      rintro ⟨terminal, edge⟩ originalFree
      cases terminal with
      | inl terminal =>
          apply ihFree ⟨terminal, edge⟩
          have wholeFree := original_free_implies_cut_free data wellFormed selection
            (generalCutOutputStarSumEquiv data wellFormed selection
              (Sum.inl (terminalStarSigmaEquiv free ⟨terminal, edge⟩))) originalFree
          rwa [output_star_form] at wholeFree
      | inr terminal =>
          apply ihFixed ⟨terminal, edge⟩
          have wholeFree := original_free_implies_cut_free data wellFormed selection
            (generalCutOutputStarSumEquiv data wellFormed selection
              (Sum.inr (terminalStarSigmaEquiv fixed ⟨terminal, edge⟩))) originalFree
          rwa [output_star_form] at wholeFree

/-- Retain an original nonempty free end at its exact terminal star
position. The following theorem proves that position is still free. -/
def terminalRetainedFree {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed)
    (original : {edge : data.incidence.Edge //
      data.incidence.edgeForm edge = .nonemptyEnd .free}) :
    Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence :=
  (terminalStarSigmaEquiv tree).symm
    ⟨original.val, (data.incidence.mem_starEdges _).mpr (Or.inr (Or.inl original.property))⟩

/-- Literal retained original free identities are not merged. -/
theorem terminalRetainedFree_injective
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : Function.Injective (terminalRetainedFree tree) := by
  intro first second same
  have decoded := (terminalStarSigmaEquiv tree).symm.injective same
  exact Subtype.ext
    (congrArg (fun edge : Definition73StarEdge data.incidence => edge.val) decoded)

/-- Free-form preservation and the same original phase at every complete
input tuple, including all the untouched empty coordinates around it. -/
theorem terminalRetainedFree_form_and_phase
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed)
    (original : {edge : data.incidence.Edge //
      data.incidence.edgeForm edge = .nonemptyEnd .free}) :
    let located := terminalRetainedFree tree original
    (terminalData tree located.1).incidence.edgeForm located.2.val = .nonemptyEnd .free ∧
    ∀ (d : ℕ) (input : Definition73RealAssociatedVariables d data.incidence),
      (terminalMeasurableEquiv tree d input located.1).1 located.2 =
        input.1 ⟨original.val,
          (data.incidence.mem_starEdges _).mpr (Or.inr (Or.inl original.property))⟩ := by
  dsimp only
  have decoded : terminalStarSigmaEquiv tree (terminalRetainedFree tree original) =
      ⟨original.val, (data.incidence.mem_starEdges _).mpr (Or.inr (Or.inl original.property))⟩ :=
    (terminalStarSigmaEquiv tree).apply_symm_apply _
  refine ⟨original_free_implies_terminal_free tree _ ?_, ?_⟩
  · rw [decoded]
    exact original.property
  · intro d input
    rw [terminalMeasurableEquiv_phase, decoded]

/-- A concrete free birth at a cut, or the same birth under either actual
child. Here constructors retain the whole-cut named local Output label;
Below constructors retain the exact recursive branch, not merely its rank. -/
inductive FreeBirth : {data : MoleculeData} → {wellFormed : data.WellFormed} →
    (tree : CutTree data wellFormed) →
    (Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence) → Prop
  | hereFree {data : MoleculeData} {wellFormed : data.WellFormed}
      {selection : Finset data.incidence.Atom}
      {free : CutTree (generalCutOutputData data wellFormed selection true)
        (generalCutOutputData_wellFormed data wellFormed selection true)}
      {fixed : CutTree (generalCutOutputData data wellFormed selection false)
        (generalCutOutputData_wellFormed data wellFormed selection false)}
      (located : Σ terminal : TerminalComponent free,
        Definition73StarEdge (terminalData free terminal).incidence)
      (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
      (label : CreatedFreeLabel data wellFormed selection edgeClass)
      (readback : generalCutOutputStarSumEquiv data wellFormed selection
        (Sum.inl (terminalStarSigmaEquiv free located)) =
          createdFreeStar data wellFormed selection edgeClass label) :
      FreeBirth (.cut selection free fixed) ⟨Sum.inl located.1, located.2⟩
  | hereFixed {data : MoleculeData} {wellFormed : data.WellFormed}
      {selection : Finset data.incidence.Atom}
      {free : CutTree (generalCutOutputData data wellFormed selection true)
        (generalCutOutputData_wellFormed data wellFormed selection true)}
      {fixed : CutTree (generalCutOutputData data wellFormed selection false)
        (generalCutOutputData_wellFormed data wellFormed selection false)}
      (located : Σ terminal : TerminalComponent fixed,
        Definition73StarEdge (terminalData fixed terminal).incidence)
      (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
      (label : CreatedFreeLabel data wellFormed selection edgeClass)
      (readback : generalCutOutputStarSumEquiv data wellFormed selection
        (Sum.inr (terminalStarSigmaEquiv fixed located)) =
          createdFreeStar data wellFormed selection edgeClass label) :
      FreeBirth (.cut selection free fixed) ⟨Sum.inr located.1, located.2⟩
  | belowFree {data : MoleculeData} {wellFormed : data.WellFormed}
      {selection : Finset data.incidence.Atom}
      {free : CutTree (generalCutOutputData data wellFormed selection true)
        (generalCutOutputData_wellFormed data wellFormed selection true)}
      {fixed : CutTree (generalCutOutputData data wellFormed selection false)
        (generalCutOutputData_wellFormed data wellFormed selection false)}
      {located : Σ terminal : TerminalComponent free,
        Definition73StarEdge (terminalData free terminal).incidence}
      (birth : FreeBirth free located) :
      FreeBirth (.cut selection free fixed) ⟨Sum.inl located.1, located.2⟩
  | belowFixed {data : MoleculeData} {wellFormed : data.WellFormed}
      {selection : Finset data.incidence.Atom}
      {free : CutTree (generalCutOutputData data wellFormed selection true)
        (generalCutOutputData_wellFormed data wellFormed selection true)}
      {fixed : CutTree (generalCutOutputData data wellFormed selection false)
        (generalCutOutputData_wellFormed data wellFormed selection false)}
      {located : Σ terminal : TerminalComponent fixed,
        Definition73StarEdge (terminalData fixed terminal).incidence}
      (birth : FreeBirth fixed located) :
      FreeBirth (.cut selection free fixed) ⟨Sum.inr located.1, located.2⟩

private theorem terminal_free_original_or_birth
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (located : Σ terminal : TerminalComponent tree,
        Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalData tree located.1).incidence.edgeForm located.2.val = .nonemptyEnd .free →
      data.incidence.edgeForm (terminalStarSigmaEquiv tree located).val = .nonemptyEnd .free ∨
        FreeBirth tree located := by
  induction tree with
  | leaf data wellFormed =>
      rintro ⟨terminal, edge⟩ freeForm
      left
      exact (edgeSigmaEquiv_form data wellFormed terminal edge.val).trans freeForm
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      rintro ⟨terminal, edge⟩ freeForm
      cases terminal with
      | inl terminal =>
          rcases ihFree ⟨terminal, edge⟩ freeForm with inherited | birth
          · have wholeFree : (generalCutData data wellFormed selection).incidence.edgeForm
                (generalCutOutputStarSumEquiv data wellFormed selection
                  (Sum.inl (terminalStarSigmaEquiv free ⟨terminal, edge⟩))).val =
                    .nonemptyEnd .free := by
              rw [output_star_form]
              exact inherited
            rcases cut_free_original_or_created data wellFormed selection _ wholeFree with
              original | ⟨edgeClass, label, readback⟩
            · exact Or.inl original
            · exact Or.inr (FreeBirth.hereFree ⟨terminal, edge⟩ edgeClass label readback)
          · exact Or.inr (FreeBirth.belowFree birth)
      | inr terminal =>
          rcases ihFixed ⟨terminal, edge⟩ freeForm with inherited | birth
          · have wholeFree : (generalCutData data wellFormed selection).incidence.edgeForm
                (generalCutOutputStarSumEquiv data wellFormed selection
                  (Sum.inr (terminalStarSigmaEquiv fixed ⟨terminal, edge⟩))).val =
                    .nonemptyEnd .free := by
              rw [output_star_form]
              exact inherited
            rcases cut_free_original_or_created data wellFormed selection _ wholeFree with
              original | ⟨edgeClass, label, readback⟩
            · exact Or.inl original
            · exact Or.inr (FreeBirth.hereFixed ⟨terminal, edge⟩ edgeClass label readback)
          · exact Or.inr (FreeBirth.belowFixed birth)

/-- Every actual terminal nonempty free position is a retained original
free end or has a literal local free birth somewhere in this SAME tree. -/
theorem terminal_free_retained_or_birth
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed)
    (located : Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence)
    (freeForm : (terminalData tree located.1).incidence.edgeForm located.2.val =
      .nonemptyEnd .free) :
    (∃ original : {edge : data.incidence.Edge //
        data.incidence.edgeForm edge = .nonemptyEnd .free},
      terminalRetainedFree tree original = located) ∨ FreeBirth tree located := by
  rcases terminal_free_original_or_birth tree located freeForm with originalFree | birth
  · left
    refine ⟨⟨(terminalStarSigmaEquiv tree located).val, originalFree⟩, ?_⟩
    exact (terminalStarSigmaEquiv tree).symm_apply_apply located
  · exact Or.inr birth

end

end Boltzmann.Molecule.ActualTerminalFreeBirth
