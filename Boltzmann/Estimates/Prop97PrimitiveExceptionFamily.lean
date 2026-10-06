module

public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts

/-!
# Exact primitive exception family on the same actual profile cell

The final bad components give all their literal source atom pairs, before
any dense-layer selection. The source is the immediate parent of the
actual free output; reflection through an original O-deletion prefix is
not asserted here. No physical state selects this family or its ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section

/-- The same finished final list and fixed profile produce exactly one
disjoint owned primitive-strong pair per newly computed bad component.
The finished field is the genuine nonprimitive refinement output. -/
theorem q97_actual_primitive_exception_family
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments) (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (mol : F.incidence.CutMolecule) (_sound : mol.Sound)
      (R : Set (Definition94Variables d F.incidence)) (gain : InitialGainSet F)
      (_finished : ∀ j X, mol[j]? = some X → X.IsThirtyThreeA →
        ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
          ¬ F.incidence.PrimitivePair F.layers n n' →
          InitialGainGoodness.Component.IsGood gain
            (GoodnessContext.mk nativeD.eps R F.links F.layers) (mol.take j) X)
      (code : Fin (q1217ActualPrimitivePortCellSplitting F
        (generalCutOutputData_wellFormed source wf A true) mol d nativeD.eps).numCases),
    let cell := q1217ActualPrimitivePortCell F
      (generalCutOutputData_wellFormed source wf A true) mol d nativeD.eps R code
    let cellCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, cell, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain cellCtx mol
    let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' cell
    ∃ pairs : Finset (Finset source.incidence.Atom),
      pairs = bad.image (fun i => (mol[i.val]).atoms.image decode) ∧
      pairs.card = bad.card ∧
      (∀ pair ∈ pairs, ∀ a ∈ pair, a ∈ A) ∧
      (∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) ∧
      ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
        source.incidence.PrimitivePair source.layers n n' ∧
        source.incidence.ActualUniformStrongPairPorts D originalCell n n' ∧
        ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
          (q1217PhysicalStateData D z) n n' := by
  intro F atoms decode nativeD mol sound R gain finished code cell cellCtx bad originalCell
  let pairs := bad.image fun i => (mol[i.val]).atoms.image decode
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have two (i : Fin mol.length) (member : i ∈ bad) : (mol[i.val]).atoms.card = 2 := by
    obtain ⟨⟨n, n', different, carrier, _⟩, _⟩ :=
      (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from member)).2.1
    rw [carrier, Finset.card_pair different]
  have imageApart (i j : Fin mol.length) (different : i ≠ j) :
      Disjoint ((mol[i.val]).atoms.image decode) ((mol[j.val]).atoms.image decode) := by
    rw [Finset.disjoint_left]
    intro atom inFirst inSecond
    obtain ⟨a, aMem, aEq⟩ := Finset.mem_image.mp inFirst
    obtain ⟨b, bMem, bEq⟩ := Finset.mem_image.mp inSecond
    have same := injective (aEq.trans bEq.symm)
    subst b
    exact Finset.disjoint_left.mp
      (sound.disjoint i.val j.val (fun h => different (Fin.ext h))
        (mol[i.val]) (mol[j.val]) (List.getElem?_eq_getElem i.isLt)
          (List.getElem?_eq_getElem j.isLt)) aMem bMem
  have pairInjective : Set.InjOn (fun i : Fin mol.length => (mol[i.val]).atoms.image decode) bad := by
    intro i first j _second same
    change (mol[i.val]).atoms.image decode = (mol[j.val]).atoms.image decode at same
    by_contra different
    obtain ⟨a, belongs⟩ := Finset.card_pos.mp (by rw [two i first]; omega)
    have inFirst : decode a ∈ (mol[i.val]).atoms.image decode := Finset.mem_image_of_mem decode belongs
    have inSecond : decode a ∈ (mol[j.val]).atoms.image decode := by rw [← same]; exact inFirst
    exact Finset.disjoint_left.mp (imageApart i j different) inFirst inSecond
  have count : pairs.card = bad.card := Finset.card_image_of_injOn pairInjective
  refine ⟨pairs, rfl, count, ?_, ?_, ?_⟩
  · intro pair member a belongs
    obtain ⟨i, _inBad, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨n, _atN, rfl⟩ := Finset.mem_image.mp belongs
    exact of_decide_eq_true (atoms n).property
  · intro first firstMem second secondMem different
    obtain ⟨i, _inBadI, rfl⟩ := Finset.mem_image.mp firstMem
    obtain ⟨j, _inBadJ, rfl⟩ := Finset.mem_image.mp secondMem
    exact imageApart i j (fun same => different (congrArg
      (fun k : Fin mol.length => (mol[k.val]).atoms.image decode) same))
  · intro pair member
    obtain ⟨i, inBad, rfl⟩ := Finset.mem_image.mp member
    have flags := (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from inBad)).2
    obtain ⟨_present, n, n', different, carrier, _layers, certificate, primitive⟩ :=
      q1217_actual_free_primitive_port_cell_original_linked_geometry source wf regular full noTwo
        A convex D mol R gain finished code i flags.1 flags.2
    have sourceDifferent : decode n ≠ decode n' := fun h => different (injective h)
    have sourceCarrier : (mol[i.val]).atoms.image decode = {decode n, decode n'} := by
      simp only [carrier, Finset.image_insert, Finset.image_singleton]
    rcases primitive with forward | backward
    · refine ⟨decode n, decode n', sourceDifferent, sourceCarrier, forward, certificate, ?_⟩
      intro z inCell
      exact q1217_actual_strong_pair_ports_strongly_degenerate source wf regular
        (q1217PhysicalStateData D z) forward (certificate.atState z inCell)
    · refine ⟨decode n', decode n, sourceDifferent.symm,
        sourceCarrier.trans (Finset.pair_comm _ _), backward, certificate.symm, ?_⟩
      intro z inCell
      exact q1217_actual_strong_pair_ports_strongly_degenerate source wf regular
        (q1217PhysicalStateData D z) backward (certificate.symm.atState z inCell)

end
end Boltzmann.HardSphere
