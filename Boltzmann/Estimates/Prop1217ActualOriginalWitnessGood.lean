module

public import Boltzmann.Estimates.Prop1217ActualOriginalGoodnessMetadata
public import Boltzmann.Estimates.Prop1217ActualUniformWitnessGood

/-!
# Uniform original witnesses in the actual output goodness context

The context uses the actual output's own links and layers, with the
original epsilon and the literal restriction.  Original pre-deletion
metadata identities discharge all output metadata compatibility through
the SAME physical prefix and cut readers.  No target link or layer
alignment is supplied, and no physical splitting-data field is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- A single original uniform witness supplies actual Definition 9.4
goodness after the real prefix and cut, with all metadata proved from
original readers.  The stated shape exclusions belong to the SAME T. -/
theorem q1217_actual_original_uniform_witness_good
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (A : Finset target.incidence.Atom) (side : Bool) {d : ℕ} (D : source.incidence.SplittingData d)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (originalLayers : ∀ n : source.incidence.Atom, D.layer n = (source.layers.atomLayer n).val)
    (regular : (generalCutOutputData target trace.target_wellFormed A side).incidence.IsRegular)
    (T : (generalCutOutputData target trace.target_wellFormed A side).incidence.proposition1217Tally)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData target trace.target_wellFormed A side).incidence)) :
    let data := generalCutOutputData target trace.target_wellFormed A side
    let actual := p1218_actual_output_splittingData target trace.target_wellFormed A side
      (q1218_actual_prefix_splittingData trace D)
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
    ∀ (i : ℕ) (sa : Finset data.incidence.Atom × Finset data.incidence.Atom), T.steps[i]? = some sa →
      ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → ¬ data.incidence.PieceIsFortyFour sa.1 sa.2 →
      ∀ w : q1217GoodWitness data.incidence, support.Nonempty →
      (∀ z ∈ support, q1217GoodWitnessValid sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData actual z) T) w) →
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
  intro data actual ctx i sa atIndex noB no44 w nonempty uniform
  let wf := generalCutOutputData_wellFormed target trace.target_wellFormed A side
  obtain ⟨epsilon, links, layers⟩ :=
    q1217_actual_original_goodness_metadata trace A side D originalLinks originalLayers
  exact q1217_actual_uniform_witness_good wf.linePathWellFormed wf.parentAcyclic regular
    actual T ctx epsilon.symm (fun p q => links _ _) layers atIndex noB no44 w nonempty uniform

end Boltzmann.HardSphere
