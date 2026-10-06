module

public import Boltzmann.Molecule.ActualOffLayerRecollision
public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank

/-!
# Actual off-layer complete-component recollision and cap preservation

Definition 12.8 / Proposition 12.9, proof Parts 1--3, printed137--139.
A later deletion in another physical layer retains the queried actual
temporal cut's complete components. Restrict the existing line/collision
graph isomorphism to the component of the SAME occurring line, then use
the proved componentwise integer rho readback on both actual cuts.

This retains empty-line components and never infers a termwise identity
from a whole-rank sum. The cap implication accepts only the original
component cap. No forest, fullness, target-F, rank correspondence, new
graph, chosen target or successful trace is supplied. Original C-cluster
rank transport and finite-prefix thin assignment remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

noncomputable section

variable {source target : MoleculeData}

private theorem c2648_owner_line (data : MoleculeData) (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent) :
    ∃ line : data.incidence.Line,
      data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line = component := by
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨data.incidence.lineOfEdge edge, ?_⟩
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    wf.linePathWellFormed (data.incidence.lineOfEdge edge) edge rfl).symm

private theorem c2648_cap_of_line_rank (data : MoleculeData) (wf : data.WellFormed)
    {Index : Type*} (index : Index ≃ data.incidence.Line)
    (Gamma : ℤ)
    (cap : ∀ line : Index,
      data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation
        (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed (index line)) ≤ Gamma) :
    ∀ component : data.incidence.MoleculeComponent,
      data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation component ≤ Gamma := by
  intro component
  obtain ⟨line, rfl⟩ := c2648_owner_line data wf component
  obtain ⟨original, rfl⟩ := index.surjective line
  exact cap original

/-- Each complete component of an unaffected actual temporal cut keeps
its own original integer rho, named by the SAME original occurring line.
This also covers the complete component of an isolated empty line. -/
theorem offLayer_componentRecollisionNumber_componentOfLine_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (line : source.ExactLayerLine layer) :
    let sourceCut := source.layerCutMoleculeData deletion.sourceWellFormed layer
    let targetLayer := AtomLayer.cast deletion.bounds_eq layer
    let targetCut := target.layerCutMoleculeData deletion.targetWellFormed targetLayer
    let sourceWF := source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer
    let targetWF := target.layerCutMoleculeData_wellFormed deletion.targetWellFormed targetLayer
    targetCut.incidence.moleculeComponentRecollisionNumber targetWF.bondOrientation
        (targetCut.incidence.moleculeComponentOfLine targetWF.lineEndWellFormed
          (target.layerCutLineEquivIdentity targetLayer
            (deletion.exactLayerLineEquiv layer line))) =
      sourceCut.incidence.moleculeComponentRecollisionNumber sourceWF.bondOrientation
        (sourceCut.incidence.moleculeComponentOfLine sourceWF.lineEndWellFormed
          (source.layerCutLineEquivIdentity layer line)) := by
  let sourceCut := source.layerCutMoleculeData deletion.sourceWellFormed layer
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let targetCut := target.layerCutMoleculeData deletion.targetWellFormed targetLayer
  let sourceWF := source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer
  let targetWF := target.layerCutMoleculeData_wellFormed deletion.targetWellFormed targetLayer
  let comparison := deletion.offLayerLayerCutLineGraphIso layer outside
  let sourceLine := source.layerCutLineEquivIdentity layer line
  let targetLine := target.layerCutLineEquivIdentity targetLayer
    (deletion.exactLayerLineEquiv layer line)
  have named : comparison.vertexEquiv sourceLine = targetLine := by
    change target.layerCutLineEquivIdentity targetLayer
      (deletion.exactLayerLineEquiv layer
        ((source.layerCutLineEquivIdentity layer).symm
          (source.layerCutLineEquivIdentity layer line))) = targetLine
    rw [Equiv.symm_apply_apply]
  have rank := comparison.componentSubgraph_circuitRank_eq
    ((sourceCut.incidence.lineCollisionGraph sourceWF.atomsHaveTwoBottomPorts).componentOf
      sourceLine)
  rw [comparison.componentEquiv_componentOf, named] at rank
  change targetCut.incidence.moleculeComponentRecollisionNumber targetWF.bondOrientation
      (targetCut.incidence.moleculeComponentOfLine targetWF.lineEndWellFormed targetLine) =
    sourceCut.incidence.moleculeComponentRecollisionNumber sourceWF.bondOrientation
      (sourceCut.incidence.moleculeComponentOfLine sourceWF.lineEndWellFormed sourceLine)
  rw [targetWF.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank,
    sourceWF.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank]
  exact rank.symm

/-- Any proved source cap on all complete components survives an actual
off-layer deletion. The target cap is derived componentwise using a real
owner line, not an assumed atom representative; empty components remain. -/
theorem offLayer_componentRecollisionNumber_le
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (Gamma : ℤ)
    (sourceCap : ∀ component :
        (source.layerCutMoleculeData deletion.sourceWellFormed layer).incidence.MoleculeComponent,
      (source.layerCutMoleculeData deletion.sourceWellFormed layer).incidence.moleculeComponentRecollisionNumber
        (source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer).bondOrientation
          component ≤ Gamma) :
    ∀ component : (target.layerCutMoleculeData deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence.MoleculeComponent,
      (target.layerCutMoleculeData deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)).incidence.moleculeComponentRecollisionNumber
        (target.layerCutMoleculeData_wellFormed deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)).bondOrientation component ≤ Gamma := by
  let sourceCut := source.layerCutMoleculeData deletion.sourceWellFormed layer
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let targetCut := target.layerCutMoleculeData deletion.targetWellFormed targetLayer
  let sourceWF := source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer
  let targetWF := target.layerCutMoleculeData_wellFormed deletion.targetWellFormed targetLayer
  apply c2648_cap_of_line_rank targetCut targetWF
    ((deletion.exactLayerLineEquiv layer).trans
      (target.layerCutLineEquivIdentity targetLayer)) Gamma
  intro original
  have rank := deletion.offLayer_componentRecollisionNumber_componentOfLine_map
    layer outside original
  have bound := rank.trans_le (sourceCap
    (sourceCut.incidence.moleculeComponentOfLine sourceWF.lineEndWellFormed
      (source.layerCutLineEquivIdentity layer original)))
  exact bound

end
end Boltzmann.Molecule.ODeletion
