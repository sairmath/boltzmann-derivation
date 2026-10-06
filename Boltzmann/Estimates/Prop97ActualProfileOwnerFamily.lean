module

public import Boltzmann.Estimates.Prop97PrimitiveExceptionFamily
public import Boltzmann.Estimates.ActualCompletedLayerCaps

/-!
# The full owner family of the SAME finished profile

Every final corrected bad index contributes its literal original atom pair.
Orient this complete family without truncating its cardinality or selecting
another tally, refiner, profile or physical state. Completion transports the
original Gamma caps independently of the profile and of any reference point.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Exact full-J evidence on the source-state preimage of this very output.
The oriented pairs retain their literal unordered owner image. -/
def q97ActualProfileOwnerFamily
    (source : MoleculeData) (wf : source.WellFormed)
    (A : Finset source.incidence.Atom) {d : ℕ}
    (D : source.incidence.SplittingData d) (epsilon : ℝ) :
    let F := generalCutOutputData source wf A true
    InitialGainSet F → OperationTree.State F.incidence
      (Definition94Variables d F.incidence) → Prop :=
  fun gain output =>
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let ctx : GoodnessContext d F.incidence :=
      ⟨epsilon, output.restriction, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain ctx output.molecule
    let support := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
    ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
      family.card = bad.card ∧
      family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
        source.layers.atomLayer pr.1 = source.layers.atomLayer pr.2 ∧
        source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
        source.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr'))

private theorem orient_entire_family
    (source : MoleculeData) {d : ℕ} (D : source.incidence.SplittingData d)
    (support : Set (Definition94Variables d source.incidence))
    (pairs : Finset (Finset source.incidence.Atom))
    (certified : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.incidence.PrimitivePair source.layers n n' ∧
      source.incidence.ActualUniformStrongPairPorts D support n n')
    (apart : ∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) :
    ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
      family.card = pairs.card ∧ family.image pairAtoms = pairs ∧
      (∀ pr ∈ family, source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
        source.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr')) := by
  let Index := {pair // pair ∈ pairs}
  have existsOrient (i : Index) : ∃ pr : source.incidence.Atom × source.incidence.Atom,
      pairAtoms pr = i.val ∧ source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
        source.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 := by
    obtain ⟨n, n', _different, carrier, primitive, uniform⟩ := certified i.val i.property
    exact ⟨(n, n'), carrier.symm, primitive, uniform⟩
  let orient (i : Index) := Classical.choose (existsOrient i)
  have spec (i : Index) := Classical.choose_spec (existsOrient i)
  have injective : Function.Injective orient := by
    intro i j h
    apply Subtype.ext
    exact (spec i).1.symm.trans ((congrArg pairAtoms h).trans (spec j).1)
  let family := (Finset.univ : Finset Index).image orient
  have sameCard : family.card = pairs.card := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ]
    exact Fintype.card_coe pairs
  have image : family.image pairAtoms = pairs := by
    ext pair
    constructor
    · intro member
      obtain ⟨pr, inFamily, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp inFamily
      rw [(spec i).1]
      exact i.property
    · intro member
      let i : Index := ⟨pair, member⟩
      exact Finset.mem_image.mpr ⟨orient i,
        Finset.mem_image_of_mem orient (Finset.mem_univ i), (spec i).1⟩
  refine ⟨family, sameCard, image, ?_, ?_⟩
  · intro pr member
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    exact (spec i).2
  · intro pr member pr' member' different
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j, _inUniv', rfl⟩ := Finset.mem_image.mp member'
    rw [(spec i).1, (spec j).1]
    exact apart i.val i.property j.val j.property (fun h => different
      (congrArg orient (Subtype.ext h)))

/-- The genuine finished CF output and its SAME profile give the complete
owner family. Sound and finished are execution certificates, not a bound on
J or a good-count premise. No physical state selects the pairs or ports. -/
theorem q97_actual_same_profile_owner_family
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments) (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (epsilon : ℝ) (epsilonRead : D.eps = epsilon) :
    let F := generalCutOutputData source wf A true
    let wfF := generalCutOutputData_wellFormed source wf A true
    ∀ (mol : F.incidence.CutMolecule) (_sound : mol.Sound)
      (R : Set (Definition94Variables d F.incidence)) (gain : InitialGainSet F)
      (_finished : ∀ j X, mol[j]? = some X → X.IsThirtyThreeA →
        ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
          ¬ F.incidence.PrimitivePair F.layers n n' →
          InitialGainGoodness.Component.IsGood gain
            (GoodnessContext.mk epsilon R F.links F.layers) (mol.take j) X)
      (code : Fin (q1217ActualPrimitivePortCellSplitting F wfF mol d epsilon).numCases),
      q97ActualProfileOwnerFamily source wf A D epsilon gain
        ⟨mol, q1217ActualPrimitivePortCell F wfF mol d epsilon R code⟩ := by
  subst epsilon
  intro F wfF mol sound R gain finished code
  obtain ⟨pairs, identity, cardinal, owned, apart, certified⟩ :=
    q97_actual_primitive_exception_family source wf regular full noTwo A convex D
      mol sound R gain finished code
  let cell := q1217ActualPrimitivePortCell F wfF mol d D.eps R code
  let support := (q1217ActualOutputState source wf A true d) ⁻¹' cell
  have physical : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.incidence.PrimitivePair source.layers n n' ∧
      source.incidence.ActualUniformStrongPairPorts D support n n' := by
    intro pair member
    obtain ⟨n, n', different, carrier, primitive, uniform, _strong⟩ := certified pair member
    exact ⟨n, n', different, carrier, primitive, uniform⟩
  obtain ⟨family, count, image, evidence, disjoint⟩ :=
    orient_entire_family source D support pairs physical apart
  refine ⟨family, count.trans cardinal, image.trans identity, ?_, disjoint⟩
  intro pr member
  have inPairs : pairAtoms pr ∈ pairs := by
    rw [← image]
    exact Finset.mem_image_of_mem pairAtoms member
  obtain ⟨primitive, uniform⟩ := evidence pr member
  exact ⟨owned _ inPairs _ (by simp [pairAtoms]),
    owned _ inPairs _ (by simp [pairAtoms]), primitive.1, primitive, uniform⟩

/-- ALL-layer Gamma is transported from the original forests and caps by
this literal completed prefix, independently of profile or state. -/
theorem q97_actual_completed_all_layer_gamma
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (caps : ∀ layer, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (gamma : ℤ)) :
    ∀ layer : AtomLayer M.data.layers.bounds,
      ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
            (gamma : ℤ) := by
  have transported := actualCompletedOriginalLayers_componentRecollision_le M N trace
    (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList completed
    (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).nodup_toList (fun layer _ => forests layer) (gamma : ℤ)
    (Int.natCast_nonneg _) (fun layer _ cluster => caps layer cluster)
  intro layer component
  exact transported layer (by simp) component

end
end Boltzmann.HardSphere
