module

public import Boltzmann.Molecule.Cutting.ToyLayerFiniteCaps
public import Boltzmann.Molecule.Cutting.ToyLayerChainNumerics

/-!
# Exact finite F membership of the layer-route diagnostic

The existing chain has nonempty lifespans on all original lines. Its
auxiliary cluster graph has no O-atom edges, and its initial-link graph has
no link edges. Finite numerical caps then place it in the existing exact
Definition 3.20 representative predicate. This is a statement about that
implemented finite family; no physical phase-space goodness certificate or
counterexample to the complete physical proposition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- Every original diagnostic line has a nonempty physical lifespan,
including the two root lines which have only lower atoms. -/
theorem all_line_lifespans (n : ℕ) :
    (layers n).AllParticleLinesHaveNonemptyLifespan := by
  intro line
  change (if 1 ≤ line.val.val ∧ line.val.val ≤ n
    then FinishLayer.physical bounds.top else FinishLayer.rootSentinel).Contains bounds.bottom
  split_ifs <;> simp [FinishLayer.Contains, bounds, LayerBounds.bottom, LayerBounds.top]

/-- Both exact clause-C forests follow from their actual empty edge
carriers. No component or cycle count is postulated. -/
theorem exact_clauseC (n : ℕ) (hn : 0 < n) :
    (moleculeData n).ExactDefinition320ClauseC (wellFormed n hn) := by
  classical
  constructor
  · intro layer
    letI := (moleculeData n).exactLayerClusterFintype layer
    letI : IsEmpty ((moleculeData n).LayerOAtom layer) := ⟨fun atom => by
      have hkind : AtomKind.C = .O := atom.1.2
      cases hkind⟩
    let G := (moleculeData n).exactLayerAuxiliaryClusterMultigraph (wellFormed n hn) layer
    apply G.circuitRank_eq_zero_iff_isForest.mp
    have hlow := G.circuitRank_nonneg
    have hhigh := G.circuitRank_le_card_edge
    have hempty : Fintype.card ((moleculeData n).LayerOAtom layer) = 0 := Fintype.card_eq_zero
    rw [hempty] at hhigh
    omega
  · letI := (moleculeData n).bottomInitialLinkEdgeFintype (wellFormed n hn)
    letI : IsEmpty ((moleculeData n).BottomInitialLinkEdge (wellFormed n hn)) :=
      ⟨fun edge => Fin.elim0 edge.1.val⟩
    let G := (moleculeData n).bottomInitialLinkMultigraph (wellFormed n hn)
    apply G.circuitRank_eq_zero_iff_isForest.mp
    have hlow := G.circuitRank_nonneg
    have hhigh := G.circuitRank_le_card_edge
    have hempty : Fintype.card ((moleculeData n).BottomInitialLinkEdge (wellFormed n hn)) = 0 :=
      Fintype.card_eq_zero
    rw [hempty] at hhigh
    omega

/-- The diagnostic satisfies the existing exact F representative predicate
for finite numerical caps on its actual original cluster carriers. The
previous numerical selection and paired-bond computations still refer to
this same labeled molecule. -/
theorem exactF_parameters_exist (n : ℕ) (hn : 0 < n) :
    ∃ parameters : MoleculeData.Definition320Parameters,
      MoleculeData.ExactIsFRepresentative parameters (labeled n hn) :=
  MoleculeData.toy_exists_exactF_parameters (labeled n hn) rfl
    (all_line_lifespans n) (clauseB n hn) (exact_clauseC n hn) (clauseD n hn)

end
end Boltzmann.Molecule.ToyLayerChainFixture
