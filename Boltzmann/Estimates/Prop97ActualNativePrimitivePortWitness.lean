module

public import Boltzmann.Estimates.Prop97ActualPrefixRetainedWitnessTransport
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCost
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# Actual native E witnesses use the original witness fee

Every static witness on the target of one actual O-prefix embeds in the
original static witness carrier at its literal retained port names. The
native first-hit classifier therefore uses no more cases than the original
classifier at the SAME original corrected-rho threshold. This supplies a
fee transport; it does not assert survival of an original chosen witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_prefix_witness_predicate
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (full : source.IsFull) (k : ℕ) (witness : q97PrimitivePortWitness target k) :
    q97PrimitivePortWitnessPredicate source k (fun i =>
      (q1218_actual_prefix_portEmbedding trace (witness.val i).1,
        q1218_actual_prefix_portEmbedding trace (witness.val i).2)) := by
  constructor
  · intro i
    obtain ⟨different, primitive, whole, firstFree, secondFree,
      firstRegular, secondRegular, raw⟩ := witness.property.1 i
    have reflected := q97_prefix_pair_raw_strong_geometry_reflection trace full
      (target.incidence.portAtom (witness.val i).1)
      (target.incidence.portAtom (witness.val i).2)
      (witness.val i).1 (witness.val i).2
      ⟨rfl, rfl, whole, firstFree, secondFree, raw, firstRegular, secondRegular⟩
    obtain ⟨_firstOwner, _secondOwner, originalWhole, originalFirstFree,
      originalSecondFree, originalRaw, originalFirstRegular, originalSecondRegular⟩ := reflected
    change source.incidence.portAtom
        (q1218_actual_prefix_portEmbedding trace (witness.val i).1) ≠
      source.incidence.portAtom
        (q1218_actual_prefix_portEmbedding trace (witness.val i).2) ∧ _
    rw [q1218_actual_prefix_portAtom, q1218_actual_prefix_portAtom]
    exact ⟨fun same => different (trace.retainedAtomEmbedding.injective same),
      (q97_prefix_primitive_pair_iff trace _ _).mp primitive,
      originalWhole, originalFirstFree, originalSecondFree,
      originalFirstRegular, originalSecondRegular, originalRaw⟩
  · intro i j different
    change Disjoint
      ({source.incidence.portAtom
          (q1218_actual_prefix_portEmbedding trace (witness.val i).1),
        source.incidence.portAtom
          (q1218_actual_prefix_portEmbedding trace (witness.val i).2)} :
        Finset source.incidence.Atom)
      {source.incidence.portAtom
          (q1218_actual_prefix_portEmbedding trace (witness.val j).1),
        source.incidence.portAtom
          (q1218_actual_prefix_portEmbedding trace (witness.val j).2)}
    rw [q1218_actual_prefix_portAtom, q1218_actual_prefix_portAtom,
      q1218_actual_prefix_portAtom, q1218_actual_prefix_portAtom]
    have mapped := (Finset.disjoint_map trace.retainedAtomEmbedding).mpr
      (witness.property.2 i j different)
    simpa only [Finset.map_insert, Finset.map_singleton] using mapped

/-- One actual prefix embeds native fixed-port witnesses into the original
carrier. The witness index and every port are retained literally. -/
def q97ActualPrefixPrimitivePortWitnessEmbedding
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (full : source.IsFull) (k : ℕ) :
    q97PrimitivePortWitness target k ↪ q97PrimitivePortWitness source k where
  toFun witness := ⟨fun i =>
    (q1218_actual_prefix_portEmbedding trace (witness.val i).1,
      q1218_actual_prefix_portEmbedding trace (witness.val i).2),
    actual_prefix_witness_predicate trace full k witness⟩
  inj' := by
    intro first second same
    apply Subtype.ext
    funext i
    have ports := congrArg (fun witness => witness.val i) same
    apply Prod.ext
    · exact (q1218_actual_prefix_portEmbedding trace).injective (congrArg Prod.fst ports)
    · exact (q1218_actual_prefix_portEmbedding trace).injective (congrArg Prod.snd ports)

/-- Native witness enumeration at the same k has no extra cases. -/
theorem q97_actual_prefix_primitive_port_witness_card_le
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (full : source.IsFull) (k : ℕ) :
    Fintype.card (q97PrimitivePortWitness target k) ≤
      Fintype.card (q97PrimitivePortWitness source k) :=
  Fintype.card_le_of_injective (q97ActualPrefixPrimitivePortWitnessEmbedding trace full k)
    (q97ActualPrefixPrimitivePortWitnessEmbedding trace full k).injective

namespace Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The actual native classifier is paid by the existing original E split,
with the original corrected rho and C12 threshold, on the SAME prefix. -/
theorem actual_native_primitive_port_witness_cases_le_original
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    (q97PrimitivePortWitnessTree target (q1218_actual_prefix_splittingData trace D)
      (q97PrimitivePortWitnessRhoThreshold source constants)).subCases ≤
        (primitivePortOriginalSplit input D constants).subCases := by
  rw [primitive_port_original_split_cases, q97_primitive_port_witness_tree_cases,
    q97_primitive_port_witness_tree_cases]
  exact Nat.add_le_add_right
    (q97_actual_prefix_primitive_port_witness_card_le trace input.full _) 1

/-- The six true original source clauses pay one native E classifier.
Constants and the epsilon threshold precede the source and the actual prefix;
no native atom cap, witness cardinality or fee is a premise. -/
theorem actual_native_primitive_port_witness_uniform_case_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (constants : CombinationConstants) :
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let Cstar : ℝ := 2 * ((B : ℝ) + 1) / constants.cTwelve
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1)
            (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (_input : QualifiedSourceInput source family d parameters.epsilon)
        (D : source.molecule.data.incidence.SplittingData d)
        (target : MoleculeData) (trace : ODeletionPrefix source.molecule.data target),
        ((q97PrimitivePortWitnessTree target (q1218_actual_prefix_splittingData trace D)
          (q97PrimitivePortWitnessRhoThreshold source constants)).subCases : ℝ) ≤
            (128 : ℝ) ^ source.molecule.data.incidence.atomCount *
              |Real.log parameters.epsilon| ^ (Cstar * (source.definition71Rho : ℝ)) := by
  intro B Cstar
  have original := primitive_port_original_split_uniform_case_cost_of_source_clauses
    d L Gamma dimension constants
  dsimp only at original
  obtain ⟨epsilon0, positive, atMostOne, paid⟩ := original
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source
    lowest highest lifespans carrier clauseB forests input D target trace
  have cases := actual_native_primitive_port_witness_cases_le_original input D constants target trace
  exact (Nat.cast_le.mpr cases).trans
    (paid parameters compatible sameL sameGamma small ell family source
      lowest highest lifespans carrier clauseB forests input D)

end Proposition97Qualified
end
end Boltzmann.HardSphere
