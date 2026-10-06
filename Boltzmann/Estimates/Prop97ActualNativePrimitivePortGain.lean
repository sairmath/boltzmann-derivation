module

public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortWord
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# Select the actual densest native E layer on the same completed prefix

The native SOME witness contains the original kappaE owners. Its literal
physical-layer partition supplies a largest fiber without an endpoint loss.
The existing completed Choice13 executor supplies both real partial Runs on
that fiber, with their identical final remainder. The numerical comparison
keeps the full Gamma, dimension and physical-layer loss.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ}

/-- Select the actual higher-gain Run. The decision reads both produced
Runs on the same physical restriction, links and layers. -/
def actualNativePrimitivePortChoice13Run
    {data : MoleculeData} {L : Finset data.incidence.Atom}
    {D : data.incidence.SplittingData d}
    {support : Set (Definition94Variables d data.incidence)}
    {family : Finset (data.incidence.Atom × data.incidence.Atom)} {gamma : ℕ}
    (result : ActualUniformOriginalChoice13Runs data L D support family gamma) :
    data.incidence.proposition1217Run :=
  let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
  let gain := fun R : data.incidence.proposition1217Run => proposition1217Gain d
    (ctx.goodCount (R.steps.map (fun sa =>
      (CutComponent.remainderOf data.incidence sa.1).piece sa.2))) R.fourCount
  if gain result.three ≤ gain result.one then result.one else result.three

/-- The chosen program is one of the SAME two executed Runs, with their
same final remainder and their exact component-shape certificates. -/
theorem actual_native_primitive_port_choice13_run_program
    {data : MoleculeData} {L : Finset data.incidence.Atom}
    {D : data.incidence.SplittingData d}
    {support : Set (Definition94Variables d data.incidence)}
    {family : Finset (data.incidence.Atom × data.incidence.Atom)} {gamma : ℕ}
    (result : ActualUniformOriginalChoice13Runs data L D support family gamma) :
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
    let gain := fun R : data.incidence.proposition1217Run => proposition1217Gain d
      (ctx.goodCount (R.steps.map (fun sa =>
        (CutComponent.remainderOf data.incidence sa.1).piece sa.2))) R.fourCount
    let chosen := actualNativePrimitivePortChoice13Run result
    (chosen = result.one ∨ chosen = result.three) ∧
    chosen.start = Finset.univ ∧
    chosen.remaining = result.one.remaining ∧
    q97ActualPrimitivePortRunProgram data d chosen ∧
    (∀ sa ∈ chosen.steps,
      (((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsTwo ∨
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThree ∨
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFour ∨
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFortyFour) ∧
    gain chosen = max (gain result.one) (gain result.three) := by
  intro ctx gain chosen
  by_cases preferOne : gain result.three ≤ gain result.one
  · have same : chosen = result.one := by
      exact ite_eq_left preferOne
    rw [same]
    exact ⟨Or.inl rfl, result.oneStart, rfl,
      q97_actual_primitive_port_run_program data d result.one result.oneStart,
      result.oneNormal, (max_eq_left preferOne).symm⟩
  · have same : chosen = result.three := by
      exact ite_eq_right preferOne
    rw [same]
    exact ⟨Or.inr rfl, result.threeStart, result.threeEnd.trans result.oneEnd.symm,
      q97_actual_primitive_port_run_program data d result.three result.threeStart,
      fun sa member => Or.inl (result.threeNormal sa member),
      (max_eq_right (le_of_not_ge preferOne)).symm⟩

private theorem native_layer_count_le
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (L : ℕ) (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L) :
    Fintype.card (AtomLayer N.data.layers.bounds) ≤ L := by
  rw [LayerBounds.card_atomLayer, ← trace.bounds_eq, lowest]
  omega

private theorem native_largest_layer_density
    (data : MoleculeData) {k : ℕ} (witness : q97PrimitivePortWitness data k)
    (L : ℕ) (layerCount : Fintype.card (AtomLayer data.layers.bounds) ≤ L) :
    ∃ layer : AtomLayer data.layers.bounds,
      k ≤ L * (q97PrimitivePortOriginalLayerFamily data witness layer).card := by
  let fibers := fun layer : AtomLayer data.layers.bounds =>
    (q97PrimitivePortOriginalLayerFamily data witness layer).card
  have nonempty : (Finset.univ : Finset (AtomLayer data.layers.bounds)).Nonempty :=
    ⟨data.layers.bounds.bottom, Finset.mem_univ _⟩
  obtain ⟨layer, _present, largest⟩ := Finset.exists_max_image Finset.univ fibers nonempty
  obtain ⟨_cardinal, _recorded, _primitive, _apart, _layers, total⟩ :=
    q97_primitive_port_owner_family_ledger data witness
  have sumBound : (∑ other : AtomLayer data.layers.bounds, fibers other) ≤
      Fintype.card (AtomLayer data.layers.bounds) * fibers layer := by
    calc
      _ ≤ ∑ _other : AtomLayer data.layers.bounds, fibers layer :=
        Finset.sum_le_sum (fun other member => largest other member)
      _ = _ := by
        simpa only [Finset.card_univ] using
          (Finset.sum_const_nat (s := Finset.univ) (m := fibers layer)
            (f := fun _other : AtomLayer data.layers.bounds => fibers layer)
            (fun _other _member => rfl))
  refine ⟨layer, ?_⟩
  calc
    k = ∑ other : AtomLayer data.layers.bounds, fibers other := total.symm
    _ ≤ Fintype.card (AtomLayer data.layers.bounds) * fibers layer := sumBound
    _ ≤ L * fibers layer := Nat.mul_le_mul_right (fibers layer) layerCount

/-- Choose one real physical-layer fiber from the SAME native E Word.
Every original kappaE owner is in the native partition, and the existing
Choice13 numerical lemma pays its exact L loss. Both produced programs
retain the same literal remainder; no target count or gain is assumed. -/
theorem actual_native_primitive_port_word_dense_completed_choice13_execution
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source factorFamily d D.eps)
    (constants : CombinationConstants) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (parameters : MoleculeData.Definition320Parameters)
    (sourceCaps : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (L : ℕ) (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (code : Fin (Fintype.card (q97PrimitivePortWitness N.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let nativeD := q1218_actual_prefix_splittingData trace D
    let witness := q97PrimitivePortWitnessAt N.data k code
    let word := actualNativePrimitivePortWord input D constants N.data trace
    let leaf := (actualNativePrimitivePortLeafEquiv input D constants N.data trace).symm code.castSucc
    let support := (goodnessContext input word leaf).restriction
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨nativeD.eps, support, N.data.links, N.data.layers⟩
    support = ∅ ∨ ∃ layer : AtomLayer N.data.layers.bounds,
      ∃ result : ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt layer) nativeD support
        (q97PrimitivePortOriginalLayerFamily N.data witness layer) parameters.recollisionCap,
        k ≤ L * (q97PrimitivePortOriginalLayerFamily N.data witness layer).card ∧
        q97ActualPrimitivePortRunProgram N.data d result.one ∧
        q97ActualPrimitivePortRunProgram N.data d result.three ∧
        result.one.remaining = result.three.remaining ∧
        upsilon d ^ 2 /
          (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
            (k : ℝ) ≤
          max (upsilon d / 2 * (result.selected.card : ℝ))
            (proposition1217Gain d
              (ctx.goodCount (result.three.steps.map (fun sa =>
                (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
              result.three.fourCount) := by
  intro k nativeD witness word leaf support ctx
  have layerPositive : 0 < L := by
    have nonempty := source.molecule.data.layers.bounds.nonempty
    omega
  have layerCount := native_layer_count_le N trace L lowest highest
  obtain ⟨layer, density⟩ := native_largest_layer_density N.data witness L layerCount
  have executed : ∀ physicalLayer : AtomLayer N.data.layers.bounds,
      support = ∅ ∨ ∃ result : ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt physicalLayer) nativeD support
        (q97PrimitivePortOriginalLayerFamily N.data witness physicalLayer)
        parameters.recollisionCap,
        q97ActualPrimitivePortRunProgram N.data d result.one ∧
        q97ActualPrimitivePortRunProgram N.data d result.three :=
    (actual_native_primitive_port_word_completed_choice13_execution
      D input constants N trace sourceForests sourceNoTwo parameters sourceCaps completed code).2.2
  rcases executed layer with empty | ⟨result, oneProgram, threeProgram⟩
  · exact Or.inl empty
  · refine Or.inr ⟨layer, result, density, oneProgram, threeProgram,
      result.oneEnd.trans result.threeEnd.symm, ?_⟩
    let good : ℕ := ctx.goodCount (result.three.steps.map (fun sa =>
      (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))
    have familyBound : (q97PrimitivePortOriginalLayerFamily N.data witness layer).card ≤
        good + (2 * parameters.recollisionCap + 2) * result.selected.card := result.familyBound
    have four : result.three.fourCount ≤ result.selected.card := result.threeFour
    exact q1217_choice13_dense_layer_gain_numeric d parameters.recollisionCap L k
      (q97PrimitivePortOriginalLayerFamily N.data witness layer).card result.selected.card
      good result.three.fourCount layerPositive density familyBound four

end
end Boltzmann.HardSphere.Proposition97Qualified
