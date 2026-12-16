module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterTargetEquivalences

/-!
# Link, precedence, and root-line laws of the canonical reconstruction

Final batch of the target-side commuting laws.  The initial-link ends law
follows from the link naming and the attached-end presentation; the
root-line law follows from the finish-layer naming; and the precedence law
transports the transitive parent order in both directions, using that a
parent step shares one edge with both atoms, so membership in the selected
component propagates along every parent chain.

Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Initial-link ends commute with the target-side equivalences. -/
theorem definition57ExactClusterTargetLinkEnds_map
    (link : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Link) :
    globalDeletion.target.links.linkEnds
        (definition57ExactClusterTargetLinkEquiv
          M globalDeletion cluster link).1 =
      Sym2.map (fun endEdge =>
          (definition57ExactClusterTargetBottomEndEquiv
            M globalDeletion cluster endEdge).1)
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).links.linkEnds link) := by
  show globalDeletion.target.links.linkEnds
      ((componentRestrictionLinkNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm link).1 =
    Sym2.map (fun endEdge =>
        ((bottomEndNaming globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}).symm endEdge).1)
      ((definition57ExactClusterReconstructionData
        M globalDeletion cluster).links.linkEnds link)
  rw [show (definition57ExactClusterReconstructionData
      M globalDeletion cluster).links.linkEnds link =
    Sym2.map (bottomEndNaming globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion cluster})
      (((componentRestrictionLinkNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm link).linkEnds) from rfl]
  rw [Sym2.map_map]
  rw [show ((fun endEdge =>
      ((bottomEndNaming globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm endEdge).1) ∘
      (bottomEndNaming globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster})) =
    fun endEdge : ComponentRestrictionBottomEnd globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster} => endEdge.1 from
    funext fun endEdge => by rw [Function.comp_apply,
      Equiv.symm_apply_apply]]
  exact (ComponentRestrictionLink.linkEnds_map_val
    ((componentRestrictionLinkNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm link)).symm

/-- Root lines commute with the target-side line equivalence. -/
theorem definition57ExactClusterTargetIsRootLine_iff
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    globalDeletion.target.layers.IsRootLine
        (definition57ExactClusterTargetLineEquiv
          M globalDeletion cluster line).1 ↔
      (definition57ExactClusterReconstructionData
        M globalDeletion cluster).layers.IsRootLine line := by
  have h := finishLayer_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionLineNaming globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm line)
  rw [Equiv.apply_symm_apply] at h
  show globalDeletion.target.layers.finishLayer
      ((componentRestrictionLineNaming globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm line).1 = .rootSentinel ↔
    (definition57ExactClusterReconstructionData
      M globalDeletion cluster).layers.finishLayer line = .rootSentinel
  rw [← h]
  exact Iff.rfl

/-! ## Precedence transport -/

variable {data : MoleculeData}
  {components : Finset data.incidence.MoleculeComponent}

/-- An edge incident to an atom of the selected components is itself in the
selected components. -/
theorem definition57Exact_edgeInComponents_of_atomIncident
    {atom : data.incidence.Atom}
    (hatom : data.AtomInMoleculeComponents components atom)
    {side : Side} {edge : data.incidence.Edge}
    (hincident : data.incidence.EdgeAtAtomOnSide atom side edge) :
    data.EdgeInMoleculeComponents components edge := by
  rcases hatom with ⟨witnessEdge, witnessSide, hwitness, hwitnessIncident⟩
  have hadjacent : data.incidence.MoleculeEdgeAdjacent witnessEdge edge :=
    ⟨atom, witnessSide, side, hwitnessIncident, hincident⟩
  have hsame : data.incidence.SameMoleculeComponent witnessEdge edge :=
    Relation.EqvGen.rel _ _ hadjacent
  show data.incidence.moleculeComponentOfEdge edge ∈ components
  rw [← (data.incidence.moleculeComponentOfEdge_eq_iff
    witnessEdge edge).mpr hsame]
  exact hwitness

/-- A parent step propagates membership in the selected components. -/
theorem definition57Exact_atomInComponents_of_parent
    {parent child : data.incidence.Atom}
    (hparent : data.incidence.Parent parent child)
    (hmem : data.AtomInMoleculeComponents components parent) :
    data.AtomInMoleculeComponents components child := by
  rcases hparent with ⟨edge, -, hparentIncident, hchildIncident⟩
  exact ⟨edge, .top,
    definition57Exact_edgeInComponents_of_atomIncident
      hmem hparentIncident, hchildIncident⟩

variable (hsource : data.WellFormed)

/-- Precedence commutes with the target-side atom equivalence. -/
theorem definition57ExactClusterTargetPrecedes_iff
    (first second : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Atom) :
    globalDeletion.target.incidence.Precedes
        (definition57ExactClusterTargetAtomEquiv
          M globalDeletion cluster first).1
        (definition57ExactClusterTargetAtomEquiv
          M globalDeletion cluster second).1 ↔
      (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Precedes first second := by
  have step_iff : ∀ (a b : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Atom),
      (definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.Parent a b ↔
        globalDeletion.target.incidence.Parent
          ((componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm a).1
          ((componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm b).1 := by
    intro a b
    have h := parent_naming_iff globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion cluster}
      ((componentRestrictionAtomNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm a)
      ((componentRestrictionAtomNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  constructor
  · intro htarget
    have hstrong : ∀ (X Y : globalDeletion.target.incidence.Atom),
        Relation.TransGen globalDeletion.target.incidence.Parent X Y →
        ∀ (a : (definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.Atom),
          ((componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm a).1 = X →
          ∃ b, ((componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm b).1 = Y ∧
            Relation.TransGen (definition57ExactClusterReconstructionData
              M globalDeletion cluster).incidence.Parent a b := by
      intro X Y hchain
      induction hchain with
      | single hparent =>
          intro a ha
          rename_i Z
          have hmemZ : globalDeletion.target.AtomInMoleculeComponents
              {definition57ExactClusterTargetComponent M globalDeletion
                cluster} Z := by
            have hmemX := (globalDeletion.target.mem_atomsInMoleculeComponents_iff
              _ _).mp ((componentRestrictionAtomNaming globalDeletion.target
                {definition57ExactClusterTargetComponent M globalDeletion
                  cluster}).symm a).2
            rw [ha] at hmemX
            exact definition57Exact_atomInComponents_of_parent hparent hmemX
          refine ⟨componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}
            ⟨Z, (globalDeletion.target.mem_atomsInMoleculeComponents_iff
              _ _).mpr hmemZ⟩, ?_, ?_⟩
          · rw [Equiv.symm_apply_apply]
          · refine Relation.TransGen.single ?_
            rw [step_iff]
            rw [Equiv.symm_apply_apply, ha]
            exact hparent
      | tail hrest hlast ih =>
          intro a ha
          rcases ih a ha with ⟨b, hb, hchain⟩
          rename_i Zmid Z
          have hmemZ : globalDeletion.target.AtomInMoleculeComponents
              {definition57ExactClusterTargetComponent M globalDeletion
                cluster} Z := by
            have hmemMid := (globalDeletion.target.mem_atomsInMoleculeComponents_iff
              _ _).mp ((componentRestrictionAtomNaming globalDeletion.target
                {definition57ExactClusterTargetComponent M globalDeletion
                  cluster}).symm b).2
            rw [hb] at hmemMid
            exact definition57Exact_atomInComponents_of_parent hlast hmemMid
          refine ⟨componentRestrictionAtomNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}
            ⟨Z, (globalDeletion.target.mem_atomsInMoleculeComponents_iff
              _ _).mpr hmemZ⟩, ?_, ?_⟩
          · rw [Equiv.symm_apply_apply]
          · refine Relation.TransGen.tail hchain ?_
            rw [step_iff]
            rw [Equiv.symm_apply_apply, hb]
            exact hlast
    rcases hstrong _ _ htarget second rfl with ⟨b, hb, hchain⟩
    have hfirst : b = first := by
      apply (componentRestrictionAtomNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm.injective
      exact Subtype.ext hb
    rw [hfirst] at hchain
    exact hchain
  · intro hcarrier
    induction hcarrier with
    | single hparent =>
        exact Relation.TransGen.single ((step_iff _ _).mp hparent)
    | tail _ hlast ih =>
        exact Relation.TransGen.tail ih ((step_iff _ _).mp hlast)

end

end Boltzmann.HardSphere
