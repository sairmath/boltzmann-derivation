module

public import Boltzmann.Estimates.Prop1217ActualDenseOwnedChargeFamily
public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadStrongGeometry

/-!
# The singleton dense family with linked original physical ports

Use the SAME actual singleton refinement and its exact bad-index carrier
identity. Each selected pair inherits the complete physical certificate
from that bad singleton, before the original-layer selection and primitive
orientation. Reversing an orientation reverses the SAME certificate ports.

The tree bound, actual charges, support owners, elementary/Four outputs,
and preserved good subsequence are those of the existing refinement. The
additional field is the necessary input to the actual Choice1 physical
pair consumer; the existing Choice3 port input follows from its public
projection. No general restriction or integral conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section

/-- The actual singleton dense family keeps one SAME-port physical
certificate for every owned primitive pair, on the original source. -/
theorem q1217_actual_free_dense_owned_linked_port_charge_family
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let _decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    ∀ (gain : InitialGainSet F)
      (_phase : ∀ z ∈ ({point} : Set _), ∀ e f,
        F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence {point})
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, {point}⟩ ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).restriction ⊆ {point} ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, {point}⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, {point}⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, {point}⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         (∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family,
              pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.definition124IsStronglyDegenerate source.layers D pr.1 pr.2 ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualStrongPairPorts D pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F atoms _decode nativeD point ctx gain phase monotone T whole
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_classified_charge_pair_family source wf regular full
    noTwo forest A convex D gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, familyData, kept⟩ := outputs branch
  obtain ⟨pairs, count, _two, apart, identity, classified⟩ := familyData
  refine ⟨legal, sound, subset, elementary, four, charge, ?_, kept⟩
  let output := branch.run ⟨q1217TallyComponents T, {point}⟩
  let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
  let decode : F.incidence.Atom → source.incidence.Atom := fun a => (atoms a).val
  have pairRead (pair : Finset source.incidence.Atom) (member : pair ∈ pairs)
      (a b : source.incidence.Atom) (carrier : pair = {a, b}) :
      a ∈ A ∧ b ∈ A ∧ source.incidence.ActualStrongPairPorts D a b := by
    obtain ⟨i, inBad, pairIdentity⟩ := (identity pair).mp member
    have flags := (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from inBad)).2
    obtain ⟨n, n', _different, nativeCarrier, _layers, sourceWitness⟩ :=
      q1217_actual_free_bad33A_original_strong_pair_ports source wf regular full noTwo
        A convex D gain T tree branch i.val (output.molecule[i.val]) flags.1 flags.2
    have firstIn : decode n ∈ A := of_decide_eq_true (atoms n).property
    have secondIn : decode n' ∈ A := of_decide_eq_true (atoms n').property
    have originalCarrier : pair = {decode n, decode n'} := by
      rw [pairIdentity, nativeCarrier]
      simp only [Finset.image_insert, Finset.image_singleton, decode, atoms]
    rcases pair_eq_cases sourceWitness.1 (originalCarrier.symm.trans carrier) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨firstIn, secondIn, sourceWitness⟩
    · exact ⟨secondIn, firstIn, sourceWitness.symm⟩
  obtain ⟨layer, selected, selectedSubset, density, onLayer, selectedClassified⟩ :=
    q1217_classified_family_original_dense_layer source D pairs classified L lowest highest
  have selectedApart : ∀ first ∈ selected, ∀ second ∈ selected, first ≠ second →
      Disjoint first second := by
    intro first firstMem second secondMem different
    exact apart first (selectedSubset firstMem) second (selectedSubset secondMem) different
  obtain ⟨family, cardinal, image, strongPrimitive, familyApart⟩ :=
    q1217_classified_original_family_orientation source D selected selectedClassified selectedApart
  refine ⟨layer, family, ?_, ?_, familyApart⟩
  · rw [← count, cardinal]
    exact density
  · intro pr member
    have carrier : pairAtoms pr ∈ selected := by
      rw [← image]
      exact Finset.mem_image_of_mem _ member
    have first := onLayer (pairAtoms pr) carrier pr.1 (by simp [pairAtoms])
    have second := onLayer (pairAtoms pr) carrier pr.2 (by simp [pairAtoms])
    obtain ⟨strong, primitive⟩ := strongPrimitive pr member
    obtain ⟨firstIn, secondIn, certificate⟩ :=
      pairRead (pairAtoms pr) (selectedSubset carrier) pr.1 pr.2 rfl
    exact ⟨firstIn, secondIn, first, second, strong, primitive, certificate⟩

end
end Boltzmann.HardSphere
