module

public import Boltzmann.Molecule.MixedFixedRootCompositionPlus
public import Boltzmann.Molecule.ActualMixedParameterReader
public import Boltzmann.Molecule.ActualTerminalCutClass
public import Boltzmann.Molecule.ActualSmallTerminalThree
public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.ActualOperationGraft

/-!
# Equation (9.66) on a co-spine: interface

Locked arXiv:2408.07818v3, (9.65)–(9.66) and the explanation after (9.66)
(printed pp. 87–88), with (9.5) of Proposition 9.1(2) (p. 76).

On a co-spine (`MixedFixedRootCompositionStatement`) a selected normal `{3}`
leaf (`CoSpine.normalSelect` for an O atom, `CoSpine.collisionSelect` for a C
atom) carries the independent variables `dΩ_{Mj} = dt_n dω_n dv_{e2(n)}`
(`AngularVariables d` with `angularMeasure d`) and one cross section
`B_{Mj} = ((v_{e1(n)} - v_{e2(n)})·ω_n)_-`. Every other leaf is a kept native
kernel at the Definition 8.12 copied boundary of the current free state.

* `unweighted` is the remaining operator `I^{¬N{3}}_{M′}` of (9.66) at fixed
  selected angles: kept leaves and the base leaf integrate exactly as in
  `coSpineIntegral`; a selected leaf restores the same state and records its
  cross section in the scalar slot instead of multiplying, so that the
  accumulated scalar is `B_{N{3}}`.
* `selectedAtoms`, `selectedTerminalComponents`, `terminalCoordinates` name
  the selected variables by the literal selected atoms and their actual
  terminals (head-first order, not a cardinality-chosen bijection).
* `Parameters`, `parameterProjection`, `parameterReader`, `readbackGraph`,
  `selectedFlux` and `selectedClocks` are the readers of the selected clocks,
  partner velocities and C normals, and of the recursive cross-section
  product, on the complete original state.

The final section states the target propositions. Only `Eq966Statement` is
proved in this batch (`MixedFixedRootCompositionReorderTrace`); the others
are propositions to be proved and are not assumed anywhere.

Not claimed here: any word-level statement, any estimate, fixed-root
(Stage B) sources, `{33B}` leaves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open ActualComponentCarrierPartition ActualProjectedClockDomain
open scoped ENNReal

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The remaining operator `I^{¬N{3}}` -/

/-- **The remaining operator of (9.66) at fixed selected angles.** The base
leaf and every kept leaf integrate exactly as in `coSpineIntegral`, at the
copied boundary of the CURRENT free state and with their own epsilon factors.
A selected leaf restores the SAME state from its angle and records its cross
section in the scalar slot `obs.1`; it does not multiply. -/
def unweighted {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (choices : Choices spine) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (theta : Angles spine d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match spine with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .kept selection step _free next =>
      unweighted next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂step.kernel full d epsilon obs.2)
  | .normalSelect deletion _shape _free next =>
      unweighted next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | .collisionSelect path site kind shape _free next =>
      unweighted next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun obs => W (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 * obs.1,
          ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon obs.2 theta.1))

/-! ## Selected sites -/

/-- The number of selected leaves. -/
def selectedCount {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : ℕ :=
  match spine with
  | .leaf _ _ => 0
  | .kept _ _ _ next => selectedCount next
  | .normalSelect _ _ _ next => selectedCount next + 1
  | .collisionSelect _ _ _ _ _ next => selectedCount next + 1

/-- The literal original atoms of the selected leaves: each selected node
contributes its own site, and the remaining ones are read through the actual
free-output atom decoder of every cut, kept or selected. -/
def selectedAtoms {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Finset data.incidence.Atom :=
  match spine with
  | .leaf _ _ => ∅
  | .kept selection _ _ next =>
      (selectedAtoms next).map (P818.outputAtomEmbedding _ wf selection true)
  | .normalSelect deletion _ _ next =>
      insert deletion.site.atom ((selectedAtoms next).map
        (P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
  | .collisionSelect path site _ _ _ next =>
      insert site ((selectedAtoms next).map
        (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true))

private theorem site_not_mem_free (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atom : (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    P818.outputAtomEmbedding data wf (Finset.univ.erase site) true atom ≠ site := by
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1

private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (P818.outputAtomEmbedding data wf (Finset.univ.erase site) true) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  exact site_not_mem_free data wf site atom same

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

theorem card_selectedAtoms (spine : CoSpine tree) :
    (selectedAtoms spine).card = selectedCount spine := by
  induction spine with
  | leaf _ _ => rfl
  | kept selection step free next ih =>
      simpa only [selectedAtoms, selectedCount, Finset.card_map] using ih
  | normalSelect deletion shape free next ih =>
      change (insert deletion.site.atom ((selectedAtoms next).map
        (P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))).card = selectedCount next + 1
      rw [Finset.card_insert_of_notMem (site_not_mem_freeMap _ deletion.sourceWellFormed
        deletion.site.atom _), Finset.card_map, ih]
  | collisionSelect path site kind shape free next ih =>
      change (insert site ((selectedAtoms next).map
        (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true))).card =
          selectedCount next + 1
      rw [Finset.card_insert_of_notMem (site_not_mem_freeMap _ path site _), Finset.card_map, ih]

/-- The site of every selected coordinate, head first: index zero is the
current selected site and the successors descend through the free decoder. -/
def selectedAtomAt {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Fin (selectedCount spine) → data.incidence.Atom :=
  match spine with
  | .leaf _ _ => Fin.elim0
  | .kept selection _ _ next =>
      fun index => P818.outputAtomEmbedding _ wf selection true (selectedAtomAt next index)
  | .normalSelect deletion _ _ next =>
      Fin.cons deletion.site.atom (fun index =>
        P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index))
  | .collisionSelect path site _ _ _ next =>
      Fin.cons site (fun index =>
        P818.outputAtomEmbedding _ path (Finset.univ.erase site) true (selectedAtomAt next index))

theorem selectedAtomAt_mem (spine : CoSpine tree) :
    ∀ index, selectedAtomAt spine index ∈ selectedAtoms spine := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | kept selection step free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩
  | normalSelect deletion shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩)
  | collisionSelect path site kind shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩)

theorem selectedAtomAt_injective (spine : CoSpine tree) :
    Function.Injective (selectedAtomAt spine) := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      exact (P818.outputAtomEmbedding data wf selection true).injective.comp ih
  | @normalSelect source target deletion shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact site_not_mem_free _ deletion.sourceWellFormed deletion.site.atom
          (selectedAtomAt next index) same
      · exact (P818.outputAtomEmbedding source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).injective.comp ih
  | @collisionSelect source path site kind shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact site_not_mem_free _ path site (selectedAtomAt next index) same
      · exact (P818.outputAtomEmbedding source path (Finset.univ.erase site) true).injective.comp
          ih

private theorem selectedAtomAt_exhausts (spine : CoSpine tree) :
    ∀ atom ∈ selectedAtoms spine, ∃ index, selectedAtomAt spine index = atom := by
  induction spine with
  | leaf _ _ => intro atom member; exact False.elim (Finset.notMem_empty atom member)
  | @kept data wf selection step free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (P818.outputAtomEmbedding data wf selection true) readback).trans
        same⟩
  | @normalSelect source target deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCount next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (P818.outputAtomEmbedding source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true) readback).trans same⟩
  | @collisionSelect source path site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCount next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (P818.outputAtomEmbedding source path
          (Finset.univ.erase site) true) readback).trans same⟩

/-- The head-first site order as an equivalence onto the selected atoms;
surjectivity follows the literal insert/map membership. -/
def selectedAtomEquiv (spine : CoSpine tree) :
    Fin (selectedCount spine) ≃ ↥(selectedAtoms spine) :=
  Equiv.ofBijective (fun index => ⟨selectedAtomAt spine index, selectedAtomAt_mem spine index⟩)
    ⟨fun _ _ same => selectedAtomAt_injective spine (congrArg Subtype.val same), by
      intro atom
      obtain ⟨index, same⟩ := selectedAtomAt_exhausts spine atom.val atom.property
      exact ⟨index, Subtype.ext same⟩⟩

theorem selectedAtomEquiv_apply (spine : CoSpine tree) (index : Fin (selectedCount spine)) :
    (selectedAtomEquiv spine index).val = selectedAtomAt spine index := rfl

/-! ## The actual terminals of the selected sites -/

private theorem leaf_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : data.incidence.Atom) :
    (terminalData (.leaf data wf) (terminalOfOriginalAtom (.leaf data wf) atom)).incidence.PieceIsThree
      Finset.univ Finset.univ :=
  ActualSmallTerminalThree.component_pieceIsThree data wf shape
    ((atomSigmaEquiv data wf).symm atom).1 ((atomSigmaEquiv data wf).symm atom).2

private theorem head_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (shape : (Out data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (free : CutTree (Out data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)) :
    let fixed := CutTree.leaf (Out data wf (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    (terminalData (.cut (Finset.univ.erase site) free fixed)
      (terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  let fixed := CutTree.leaf (Out data wf (Finset.univ.erase site) false)
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
  let atom := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  have decoded : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false atom).val =
      site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wf
      (Finset.univ.erase site) false).apply_symm_apply ⟨site, by simp⟩)
  have owner : terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
    simpa only [decoded] using terminalOfOriginalAtom_inr (Finset.univ.erase site) free fixed atom
  dsimp only
  rw [owner]
  exact leaf_owner_pieceIsThree _ _ shape atom

private theorem freeMap_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (free : CutTree (Out data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atoms : Finset (Out data wf selection true).incidence.Atom)
    (good : ∀ atom ∈ atoms,
      (terminalData free (terminalOfOriginalAtom free atom)).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    ∀ atom ∈ atoms.map (P818.outputAtomEmbedding data wf selection true),
      (terminalData (.cut selection free fixed)
        (terminalOfOriginalAtom (.cut selection free fixed) atom)).incidence.PieceIsThree
          Finset.univ Finset.univ := by
  intro atom member
  obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
  change (generalCutOutputAtomEquiv data wf selection true child).val = atom at same
  subst atom
  rw [terminalOfOriginalAtom_inl]
  exact good child selected

/-- The actual terminal owning every selected site is a single-atom `{3}`. -/
theorem selectedAtoms_owner_pieceIsThree (spine : CoSpine tree) :
    ∀ atom ∈ selectedAtoms spine,
      (terminalData tree (terminalOfOriginalAtom tree atom)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  induction spine with
  | leaf _ _ =>
      intro atom member
      exact False.elim (Finset.notMem_empty atom member)
  | @kept data wf selection step free next ih =>
      exact freeMap_owner_pieceIsThree data wf selection free _ _ ih
  | @normalSelect source target deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact head_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom shape free
      · exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed _ free _ _ ih atom tail
  | @collisionSelect source path site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact head_owner_pieceIsThree _ path site shape free
      · exact freeMap_owner_pieceIsThree _ path _ free _ _ ih atom tail

/-- The actual terminals of the selected sites. -/
def selectedTerminalComponents (spine : CoSpine tree) : Finset (TerminalComponent tree) :=
  (selectedAtoms spine).image (terminalOfOriginalAtom tree)

theorem mem_selectedTerminalComponents (spine : CoSpine tree)
    (terminal : TerminalComponent tree) :
    terminal ∈ selectedTerminalComponents spine ↔
      ∃ atom ∈ selectedAtoms spine, terminalOfOriginalAtom tree atom = terminal :=
  Finset.mem_image

theorem selectedTerminalComponents_pieceIsThree (spine : CoSpine tree)
    (terminal : TerminalComponent tree) (member : terminal ∈ selectedTerminalComponents spine) :
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ := by
  obtain ⟨atom, selected, rfl⟩ := (mem_selectedTerminalComponents spine terminal).mp member
  exact selectedAtoms_owner_pieceIsThree spine atom selected

private theorem decoded_atom_eq_of_same_owner
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : data.incidence.Atom)
    (firstOwner : terminalOfOriginalAtom tree first = terminal)
    (secondOwner : terminalOfOriginalAtom tree second = terminal) : first = second := by
  obtain ⟨atom, allAtoms, _degree⟩ := shape
  have onlyAtom (other : (terminalData tree terminal).incidence.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  obtain ⟨⟨firstTerminal, firstAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective first
  obtain ⟨⟨secondTerminal, secondAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective second
  rw [terminalOfOriginalAtom_sigma] at firstOwner secondOwner
  subst firstTerminal
  subst secondTerminal
  rw [onlyAtom firstAtom, onlyAtom secondAtom]

theorem terminalOfOriginalAtom_injOn_selectedAtoms (spine : CoSpine tree) :
    Set.InjOn (terminalOfOriginalAtom tree) (selectedAtoms spine) := by
  intro first firstSelected second _secondSelected same
  exact decoded_atom_eq_of_same_owner (terminalOfOriginalAtom tree first)
    (selectedAtoms_owner_pieceIsThree spine first firstSelected) first second rfl same.symm

theorem card_selectedTerminalComponents (spine : CoSpine tree) :
    (selectedTerminalComponents spine).card = selectedCount spine := by
  rw [selectedTerminalComponents,
    Finset.card_image_of_injOn (terminalOfOriginalAtom_injOn_selectedAtoms spine),
    card_selectedAtoms]

/-- Selected atoms and their actual terminals, by the literal owner map. -/
def selectedAtomTerminalEquiv (spine : CoSpine tree) :
    ↥(selectedAtoms spine) ≃ ↥(selectedTerminalComponents spine) :=
  Equiv.ofBijective
    (fun atom => ⟨terminalOfOriginalAtom tree atom.val,
      Finset.mem_image.mpr ⟨atom.val, atom.property, rfl⟩⟩)
    ⟨by
      intro first second same
      apply Subtype.ext
      exact terminalOfOriginalAtom_injOn_selectedAtoms spine first.property second.property
        (congrArg Subtype.val same),
     by
      intro terminal
      obtain ⟨atom, selected, owner⟩ :=
        (mem_selectedTerminalComponents spine terminal.val).mp terminal.property
      exact ⟨⟨atom, selected⟩, Subtype.ext owner⟩⟩

theorem selectedAtomTerminalEquiv_apply (spine : CoSpine tree)
    (atom : ↥(selectedAtoms spine)) :
    (selectedAtomTerminalEquiv spine atom).val = terminalOfOriginalAtom tree atom.val := rfl

/-- Head-first selected coordinates named by their actual terminals. -/
def selectedTerminalEquiv (spine : CoSpine tree) :
    Fin (selectedCount spine) ≃ ↥(selectedTerminalComponents spine) :=
  (selectedAtomEquiv spine).trans (selectedAtomTerminalEquiv spine)

theorem selectedTerminalEquiv_apply (spine : CoSpine tree) (index : Fin (selectedCount spine)) :
    (selectedTerminalEquiv spine index).val =
      terminalOfOriginalAtom tree (selectedAtomAt spine index) := rfl

/-! ## The selected angular variables `dΩ_{N{3}}` -/

private instance sigmaFinite_angularMeasure (d : ℕ) : SigmaFinite (angularMeasure d) := by
  unfold angularMeasure
  infer_instance

/-- A head-first finite chart of the independent selected angles. -/
def angularCoordinates {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ) :
    Angles spine d ≃ᵐ (Fin (selectedCount spine) → AngularVariables d) :=
  match spine with
  | .leaf _ _ =>
      MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d)
  | .kept _ _ _ next => angularCoordinates next d
  | .normalSelect _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinates next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCount next + 1) => AngularVariables d) 0).symm
  | .collisionSelect _ _ _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinates next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCount next + 1) => AngularVariables d) 0).symm

/-- The recursive selected-angle law is the finite product of the
unnormalized angular measures. -/
theorem measurePreserving_angularCoordinates (spine : CoSpine tree) (d : ℕ) :
    MeasurePreserving (angularCoordinates spine d) (selectedAngleMeasure spine d)
      (Measure.pi (fun _ : Fin (selectedCount spine) => angularMeasure d)) := by
  induction spine with
  | leaf data wf =>
      change MeasurePreserving
        (MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d))
        (Measure.dirac PUnit.unit)
        (Measure.pi (fun _ : Fin 0 => angularMeasure d))
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [Measure.map_dirac' (MeasurableEquiv.measurable _)]
      exact (Measure.pi_of_empty _ _).symm
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCount next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)
  | collisionSelect _ _ _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCount next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)

/-- **The selected variables named by their actual terminals.** -/
def terminalCoordinates (spine : CoSpine tree) (d : ℕ) :
    Angles spine d ≃ᵐ (↥(selectedTerminalComponents spine) → AngularVariables d) :=
  (angularCoordinates spine d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedTerminalComponents spine) => AngularVariables d)
      (selectedTerminalEquiv spine))

theorem terminalCoordinates_apply (spine : CoSpine tree) (d : ℕ) (theta : Angles spine d)
    (index : Fin (selectedCount spine)) :
    terminalCoordinates spine d theta (selectedTerminalEquiv spine index) =
      angularCoordinates spine d theta index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedTerminalComponents spine) => AngularVariables d)
    (selectedTerminalEquiv spine)) (angularCoordinates spine d theta)
      (selectedTerminalEquiv spine index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => AngularVariables d)
    (selectedTerminalEquiv spine) (angularCoordinates spine d theta) index

/-- `dΩ_{N{3}}` is the product of `dt dω dv` over the selected terminals. -/
theorem measurePreserving_terminalCoordinates (spine : CoSpine tree) (d : ℕ) :
    MeasurePreserving (terminalCoordinates spine d) (selectedAngleMeasure spine d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponents spine) => angularMeasure d)) :=
  (measurePreserving_piCongrLeft
    (fun _ : ↥(selectedTerminalComponents spine) => angularMeasure d)
    (selectedTerminalEquiv spine)).comp (measurePreserving_angularCoordinates spine d)

theorem lintegral_selectedAngleMeasure_eq_terminal (spine : CoSpine tree) (d : ℕ)
    (F : Angles spine d → ℝ≥0∞) :
    (∫⁻ theta, F theta ∂selectedAngleMeasure spine d) =
      ∫⁻ named, F ((terminalCoordinates spine d).symm named)
        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents spine) => angularMeasure d) :=
  (measurePreserving_terminalCoordinates spine d).symm.lintegral_map_equiv F

/-! ## Readers of the selected parameters -/

/-- One (clock, partner velocity, normal vector) slot per selected leaf, in
the nested co-spine order. -/
@[reducible] def Parameters {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => Parameters next d
  | .normalSelect _ _ _ next => (ℝ × (Velocity d × Velocity d)) × Parameters next d
  | .collisionSelect _ _ _ _ _ next => (ℝ × (Velocity d × Velocity d)) × Parameters next d

@[reducible] private def parameterSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) :
    MeasurableSpace (Parameters spine d) :=
  match spine with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .kept _ _ _ next => parameterSpace next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpace next d)
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpace next d)

@[reducible] instance measurableSpaceParameters {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) :
    MeasurableSpace (Parameters spine d) := parameterSpace spine d

private theorem measurableEq_prepend (next : CoSpine tree) (d : ℕ)
    (tailEq : MeasurableEq (Parameters next d)) :
    MeasurableEq ((ℝ × (Velocity d × Velocity d)) × Parameters next d) := by
  letI := tailEq
  constructor
  have head := measurableSet_eq_fun
    (measurable_fst.fst : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × Parameters next d) ×
        ((ℝ × (Velocity d × Velocity d)) × Parameters next d) => point.1.1))
    measurable_snd.fst
  have tail := measurableSet_eq_fun
    (measurable_fst.snd : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × Parameters next d) ×
        ((ℝ × (Velocity d × Velocity d)) × Parameters next d) => point.1.2))
    measurable_snd.snd
  simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using head.inter tail

/-- Equality of complete parameter tuples is a measurable event. -/
instance measurableEqParameters (spine : CoSpine tree) (d : ℕ) :
    MeasurableEq (Parameters spine d) := by
  induction spine with
  | leaf _ _ => change MeasurableEq PUnit; infer_instance
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => exact measurableEq_prepend next d ih
  | collisionSelect _ _ _ _ _ next ih => exact measurableEq_prepend next d ih

/-- The selected parameters of an angle tuple: clock, partner velocity and,
for a selected C leaf, its normal vector (zero for a selected O leaf). -/
def parameterProjection {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ)
    (theta : Angles spine d) : Parameters spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept _ _ _ next => parameterProjection next d theta
  | .normalSelect _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, 0)), parameterProjection next d theta.2)
  | .collisionSelect _ _ _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, (theta.1.2.1 : Velocity d))),
        parameterProjection next d theta.2)

theorem measurable_parameterProjection (spine : CoSpine tree) (d : ℕ) :
    Measurable (parameterProjection spine d) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_const)).prodMk (ih.comp measurable_snd)
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
        (measurable_subtype_coe.comp measurable_fst.snd.fst))).prodMk
        (ih.comp measurable_snd)

/-- The same parameters read on a complete original state: each selected
head uses the existing literal O or C head reader, and every tail reads the
actual free-output state of its cut, kept or selected. -/
def parameterReader {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree)
    (choices : Choices spine) (orientations : Orientations spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Parameters spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept selection _ _ next =>
      parameterReader next choices orientations
        (generalCutOutput_free_isFull _ wf selection full) d epsilon
        (freeReader _ wf selection d state)
  | .normalSelect deletion _ _ next =>
      (ActualMixedParameterReader.oHeadParameterReader _ deletion.sourceWellFormed
          deletion.site.atom orientations.1 d state,
        parameterReader next choices.2 orientations.2
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) d epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state))
  | .collisionSelect path site kind shape _ next =>
      (ActualMixedParameterReader.cHeadParameterReader _ path site full kind shape choices.1
          d epsilon state,
        parameterReader next choices.2 orientations
          (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon
          (freeReader _ path (Finset.univ.erase site) d state))

theorem measurable_parameterReader (spine : CoSpine tree) (d : ℕ) :
    ∀ (choices : Choices spine) (orientations : Orientations spine)
      (full : data.IsFull) (epsilon : ℝ),
      Measurable (parameterReader spine choices orientations full d epsilon) := by
  induction spine with
  | leaf _ _ => intro choices orientations full epsilon; exact measurable_const
  | @kept data wf selection step free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ wf selection full)
        epsilon).comp (measurable_freeReader _ wf selection d)
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon
      exact (ActualMixedParameterReader.measurable_oHeadParameterReader _
        deletion.sourceWellFormed deletion.site.atom orientations.1 d).prodMk
        ((ih choices.2 orientations.2 (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) epsilon).comp
          (measurable_freeReader _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d))
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon
      exact (ActualMixedParameterReader.measurable_cHeadParameterReader _ path site full kind
        shape choices.1 d epsilon).prodMk
        ((ih choices.2 orientations
          (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) epsilon).comp
          (measurable_freeReader _ path (Finset.univ.erase site) d))

/-- The recursive cross-section product read on a complete original state:
each selected head uses its canonical incoming flux, and every tail reads the
actual free-output state. -/
def selectedFlux {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  match spine with
  | .leaf _ _ => 1
  | .kept selection _ _ next => selectedFlux next d epsilon (freeReader _ wf selection d state)
  | .normalSelect deletion _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            state.1) *
        selectedFlux next d epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .collisionSelect path site _ _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ path (Finset.univ.erase site) d state)

private theorem measurable_currentFlux (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73IncomingFlux epsilon
        (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((canonicalFamily wf atom).measurable_incomingPhasePair.comp measurable_fst))

theorem measurable_selectedFlux (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    Measurable (selectedFlux spine d epsilon) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | @kept data wf selection step free next ih =>
      exact ih.comp (measurable_freeReader _ wf selection d)
  | normalSelect deletion shape free next ih =>
      exact (measurable_currentFlux _ deletion.sourceWellFormed deletion.site.atom d epsilon).mul
        (ih.comp (measurable_freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d))
  | collisionSelect path site kind shape free next ih =>
      exact (measurable_currentFlux _ path site d epsilon).mul
        (ih.comp (measurable_freeReader _ path (Finset.univ.erase site) d))

/-- Original regular contact of every atom and the literal parameter readback. -/
def readbackGraph (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Set (Parameters spine d × Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {point | (∀ atom : data.incidence.Atom, point.2 ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReader spine choices orientations full d epsilon point.2}

theorem measurableSet_readbackGraph (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    MeasurableSet (readbackGraph spine choices orientations full d epsilon presentations) := by
  have regular : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ atom : data.incidence.Atom, state ∈
          (presentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact (regular.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst
      ((measurable_parameterReader spine d choices orientations full epsilon).comp
        measurable_snd))

private def retainedAtom (spine : CoSpine tree)
    (atom : ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedAtoms spine))) : ↥(selectedAtoms spine) :=
  ⟨atom.val, by
    by_contra absent
    exact (Finset.mem_sdiff.mp atom.property).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)⟩

/-- The selected clocks of terminal-named times, indexed as the retained
coordinates of the projected clock domain. -/
def selectedClocks (spine : CoSpine tree)
    (time : ↥(selectedTerminalComponents spine) → ℝ) :
    ↥((Finset.univ : Finset data.incidence.Atom) \ (Finset.univ \ selectedAtoms spine)) → ℝ :=
  fun atom => time (selectedAtomTerminalEquiv spine (retainedAtom spine atom))

theorem measurable_selectedClocks (spine : CoSpine tree) :
    Measurable (selectedClocks spine) := by
  apply measurable_pi_iff.mpr
  intro atom
  exact measurable_pi_apply (selectedAtomTerminalEquiv spine (retainedAtom spine atom))

/-! ## Target propositions -/

/-- **(9.66) on a co-spine.** Geometric choices exist before the dimension,
epsilon, schedule, presentations and the test such that the normalized
original integral of EVERY measurable nonnegative `Q` is the integral over the
selected angles of the remaining operator applied to `B_{N{3}} · Q`. -/
def Eq966Statement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (full : data.IsFull),
    ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            (∫⁻ state, Q state
              ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, unweighted spine choices full d epsilon theta (fun obs => obs.1 * Q obs.2)
            ∂selectedAngleMeasure spine d

/-- **(9.66) with the selected parameters and cross sections observed.** The
original law of `W (reader, selectedFlux, state)` is the selected-angle integral
of the remaining operator of `B · W (projection, (B, state))`, for every
measurable joint test, with one choice of geometry before every analytic datum. -/
def ObservationStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (full : data.IsFull),
    ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (W : Parameters spine d ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞),
        Measurable W →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            (∫⁻ state, W (parameterReader spine choices orientations full d epsilon state,
                (selectedFlux spine d epsilon state, state))
              ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, unweighted spine choices full d epsilon theta
              (fun obs => obs.1 * W (parameterProjection spine d theta, obs))
            ∂selectedAngleMeasure spine d

/-- **The recursive cross-section product is the physical product.** On a
state in regular contact for every atom, for every presentation family. -/
def FluxProductStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
    (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
    selectedFlux spine d epsilon state =
      ∏ atom ∈ selectedAtoms spine, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)

/-- **Selected clocks read back.** If the parameters of an angle tuple equal
the parameters read on a state, every selected terminal-named time is the
original clock of its selected atom. -/
def TimeReadbackStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (choices : Choices spine) (orientations : Orientations spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (theta : Angles spine d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
    parameterProjection spine d theta =
        parameterReader spine choices orientations full d epsilon state →
      ∀ atom : ↥(selectedAtoms spine),
        (terminalCoordinates spine d theta (selectedAtomTerminalEquiv spine atom)).1 =
          state.2 atom.val

/-- **Selected terminals read back (the input of Proposition 9.9).** On the
readback graph, at every selected terminal, for every presentation of its atom
with a fixed slot `H` and the same-side free slot `F`: the terminal-state
velocity at `F` is the selected partner velocity, a C atom scatters with the
selected normal, and an O atom copies its incoming pair. -/
def TerminalReadbackStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (choices : Choices spine) (orientations : Orientations spine),
    IncomingWitness spine choices orientations →
    ∀ (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (omega : ↥(selectedTerminalComponents spine) → HardSphere.CollisionNormal d)
      (time : ↥(selectedTerminalComponents spine) → ℝ)
      (velocity : ↥(selectedTerminalComponents spine) → Velocity d)
      (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (parameterProjection spine d ((terminalCoordinates spine d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
        readbackGraph spine choices orientations full d epsilon presentations →
      ∀ (terminal : ↥(selectedTerminalComponents spine))
        (atom : (terminalData tree terminal.val).incidence.Atom)
        (p : (terminalData tree terminal.val).incidence.Definition73AtomBranchPresentation atom)
        (side : Side) (H : Definition73FixedEdge (terminalData tree terminal.val).incidence)
        (F : Definition73StarEdge (terminalData tree terminal.val).incidence),
        H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) →
        F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1) →
        let localState := ActualCutTreeRegularContact.terminalState tree d
          (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val
        (localState.1 F.val).2 = velocity terminal ∧
          ((terminalData tree terminal.val).incidence.atomKind atom = .C →
            (p.outgoingPhasePair localState.1).1.2 =
                HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
                  (p.incomingPhasePair localState.1).2.2 (omega terminal : Velocity d) ∧
              (p.outgoingPhasePair localState.1).2.2 =
                HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
                  (p.incomingPhasePair localState.1).2.2 (omega terminal : Velocity d)) ∧
          ((terminalData tree terminal.val).incidence.atomKind atom = .O →
            p.outgoingPhasePair localState.1 = p.incomingPhasePair localState.1)

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder
