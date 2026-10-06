module

public import Boltzmann.Estimates.Prop1217ActualPrefixGoodnessMetadata
public import Boltzmann.Estimates.Prop1217ActualOutputGoodnessMetadata

/-!
# Original metadata discharges the actual goodness-context readers

Start with the supplied original D's bottom-link and atom-layer identities.
Read it through its SAME actual deletion prefix and free or fixed cut.
Every resulting link and layer is proved to be that of the actual output
data.  No output alignment or replacement initial-link field is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Actual prefix and output geometry generate both metadata readers
needed by the uniform Definition 9.4 witness consumers. -/
theorem q1217_actual_original_goodness_metadata
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (A : Finset target.incidence.Atom) (side : Bool) {d : ℕ} (D : source.incidence.SplittingData d)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (originalLayers : ∀ n : source.incidence.Atom, D.layer n = (source.layers.atomLayer n).val) :
    let data := generalCutOutputData target trace.target_wellFormed A side
    let actual := p1218_actual_output_splittingData target trace.target_wellFormed A side
      (q1218_actual_prefix_splittingData trace D)
    actual.eps = D.eps ∧
      (∀ e f, actual.initialLink e f → LinksEdges data.links e f) ∧
      (∀ n, actual.layer n = (data.layers.atomLayer n).val) := by
  intro data actual
  let current := q1218_actual_prefix_splittingData trace D
  have currentLinks (e f : target.incidence.Edge) (linked : current.initialLink e f) :
      ∃ first second : target.incidence.BottomEnd,
        first.val = e ∧ second.val = f ∧ Sym2.mk first second ∈ target.links.linkPairFinset := by
    obtain ⟨first, second, firstEdge, secondEdge, old⟩ := linked
    refine ⟨first, second, firstEdge, secondEdge, ?_⟩
    exact (q1218_actual_prefix_splittingData_originalLinks trace D originalLinks first second).mp
      ⟨first, second, rfl, rfl, old⟩
  exact ⟨rfl, q1217_actual_output_linksEdges target trace.target_wellFormed A side current currentLinks,
    q1217_actual_output_layer_reader target trace.target_wellFormed A side current
      (q1217_actual_prefix_layer_reader trace D originalLayers)⟩

end Boltzmann.HardSphere
