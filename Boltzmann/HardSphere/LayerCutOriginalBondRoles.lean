module

public import Boltzmann.HardSphere.LayerCutOriginalBondCompression
public import Boltzmann.Molecule.LayerCutOriginalBondBoundaries
public import Boltzmann.HardSphere.LayerCutTaggedAtomPorts

/-!
# Original cross-layer bonds recover the exact compression role edges

The proved original-bond run is paired with the actual unique cut end
selectors. Each selected role port decodes to that SAME original bond,
using its real retained and omitted incidences and fixed edge naming.
This is not an identification of edges from owner equality: both compared
cut edges are first proved to be ends on the same side of the same line.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31--32;
the merge preceding (5.88), pages 57--58; and Definition 8.1(3), pages
67--68. No original-to-candidate edge equivalence or role-port identity is
assumed. The complete original path supplies the compression run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem originalPortEdge_of_cutEnd (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (atom other : data.incidence.Atom) (side otherSide : Side)
    (form : data.incidence.edgeForm edge = .bond)
    (incident : data.incidence.EdgeAtAtomOnSide atom side edge)
    (otherIncident : data.incidence.EdgeAtAtomOnSide other otherSide edge)
    (atomLayer : data.layers.atomLayer atom = layer)
    (otherLayer : data.layers.atomLayer other ≠ layer)
    (port : (data.layerCutMoleculeData h layer).incidence.Port)
    (endSide : (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
      ((data.layerCutMoleculeData h layer).incidence.portEdge port))
    (owner : ((data.layerCutLineEquivIdentity layer).symm
      ((data.layerCutMoleculeData h layer).incidence.lineOfEdge
        ((data.layerCutMoleculeData h layer).incidence.portEdge port))).1 =
          data.incidence.lineOfEdge edge) :
    data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm port).1 = edge := by
  obtain ⟨keptPort, keptAtom, _, keptEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨omittedPort, omittedAtom, _, omittedEdge⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp otherIncident
  have kept : data.incidence.portAtom keptPort ∈ data.layers.atomsAt layer := by
    rw [keptAtom, data.layers.mem_atomsAt]
    exact atomLayer
  have omitted : data.incidence.portAtom omittedPort ∉ data.layers.atomsAt layer := by
    rw [omittedAtom, data.layers.mem_atomsAt]
    exact otherLayer
  let retained : data.LayerIncidentEdge layer := ⟨edge, keptPort, keptEdge, kept⟩
  have crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) retained.1 :=
    ⟨form, ⟨keptPort, (data.incidence.mem_portsOfEdge _ _).mpr keptEdge, kept⟩,
      ⟨omittedPort, (data.incidence.mem_portsOfEdge _ _).mpr omittedEdge, omitted⟩⟩
  let raw := (data.layerCutMoleculeData h layer).incidence
  let named := data.layerCutEdgeEquivIdentity layer (Sum.inl retained)
  have namedEnd : raw.IsEndOnSide side named :=
    data.layerCutCrossingBond_isEndOnSide h layer (data.layerCutInitialLinkCount layer)
      retained crossing ⟨atom, (data.layers.mem_atomsAt layer atom).mpr atomLayer⟩ side incident
  have namedOwner : raw.lineOfEdge named = raw.lineOfEdge (raw.portEdge port) := by
    erw [data.layerCutRawIncidence_lineOfEdge_naming]
    apply (data.layerCutLineEquivIdentity layer).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext owner.symm
  let ends := (data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed
  have same : raw.portEdge port = named := by
    cases side with
    | bottom => exact (ends.existsUnique_bottomEnd _).unique ⟨endSide, rfl⟩ ⟨namedEnd, namedOwner⟩
    | top => exact (ends.existsUnique_topEnd _).unique ⟨endSide, rfl⟩ ⟨namedEnd, namedOwner⟩
  let original := (data.layerCutPortEquivIdentity layer).symm port
  have naming := data.layerCutRawIncidence_portEdge_naming h layer
    (data.layerCutInitialLinkCount layer) original
  rw [Equiv.apply_symm_apply] at naming
  have edgeEqual : data.layerPortCutEdge layer original = Sum.inl retained :=
    (data.layerCutEdgeEquivIdentity layer).injective (naming.symm.trans same)
  exact (data.layerPortCutEdge_eq_inl_iff layer original retained).mp edgeEqual

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- For ANY actual compression at the true endpoint layers of an original
cross-layer bond, each actual selected role port decodes to that same edge. -/
theorem layerCutOriginalBond_compression_role_edges
    (edge : M.data.incidence.Edge) (parent child : M.data.incidence.Atom)
    (via : M.data.incidence.ParentVia edge parent child)
    (ordered : (M.data.layers.atomLayer child).1 < (M.data.layers.atomLayer parent).1)
    (run : Equation588MaximalEmptyRunCompression
      (layerCutExactRegularSequence parameters ell M representative)
      ((layerCutPushoutLineEquivOriginalLine parameters ell M representative).symm
        (M.data.incidence.lineOfEdge edge)))
    (lowerLayer : run.lower.1.1.1 = (M.data.layers.atomLayer child).1)
    (upperLayer : run.upper.1.1.1 = (M.data.layers.atomLayer parent).1) :
    ∀ role : Equation588MatchedEndRoleTag,
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative
        (equation588MaximalEmptyRunCompressionPortByRole run role)) = edge := by
  let lowerPhysical := layerCutSourcePhysicalLayer parameters ell M representative run.lower.1.1
  let upperPhysical := layerCutSourcePhysicalLayer parameters ell M representative run.upper.1.1
  have lowerEqual : M.data.layers.atomLayer child = lowerPhysical := Subtype.ext lowerLayer.symm
  have upperEqual : M.data.layers.atomLayer parent = upperPhysical := Subtype.ext upperLayer.symm
  have parentNotLower : M.data.layers.atomLayer parent ≠ lowerPhysical := by
    intro equal
    have values := congrArg Subtype.val (equal.trans lowerEqual.symm)
    omega
  have childNotUpper : M.data.layers.atomLayer child ≠ upperPhysical := by
    intro equal
    have values := congrArg Subtype.val (equal.trans upperEqual.symm)
    omega
  have lowerSelected : ((M.layerCut lowerPhysical).data.incidence.portEdge
      (equation588MaximalEmptyRunCompressionLowerPort run)) =
      ((M.layerCut lowerPhysical).wellFormed.lineEndWellFormed.topEndOf run.lower.1.2).1 :=
    (((M.layerCut lowerPhysical).data.incidence).mem_portsOfEdge _ _).mp
      (equation588MaximalEmptyRunCompressionLowerPort_spec run).1
  have upperSelected : ((M.layerCut upperPhysical).data.incidence.portEdge
      (equation588MaximalEmptyRunCompressionUpperPort run)) =
      ((M.layerCut upperPhysical).wellFormed.lineEndWellFormed.bottomEndOf run.upper.1.2).1 :=
    (((M.layerCut upperPhysical).data.incidence).mem_portsOfEdge _ _).mp
      (equation588MaximalEmptyRunCompressionUpperPort_spec run).1
  intro role
  cases role with
  | leftTop =>
      apply originalPortEdge_of_cutEnd M.data M.wellFormed lowerPhysical edge child parent .top .bottom
        via.1 via.2.2 via.2.1 lowerEqual parentNotLower
        (equation588MaximalEmptyRunCompressionLowerPort run)
      · erw [lowerSelected]
        exact ((M.layerCut lowerPhysical).wellFormed.lineEndWellFormed.topEndOf run.lower.1.2).2
      · erw [lowerSelected, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf]
        exact (layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative _ run.lower).trans
          ((layerCutPushoutLineEquivOriginalLine parameters ell M representative).apply_symm_apply _)
  | rightBottom =>
      apply originalPortEdge_of_cutEnd M.data M.wellFormed upperPhysical edge parent child .bottom .top
        via.1 via.2.1 via.2.2 upperEqual childNotUpper
        (equation588MaximalEmptyRunCompressionUpperPort run)
      · erw [upperSelected]
        exact ((M.layerCut upperPhysical).wellFormed.lineEndWellFormed.bottomEndOf run.upper.1.2).2
      · erw [upperSelected, RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf]
        exact (layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative _ run.upper).trans
          ((layerCutPushoutLineEquivOriginalLine parameters ell M representative).apply_symm_apply _)

/-- The original complete path constructs a compression run whose two
actual role ports recover the given original bond, retaining exact layers. -/
theorem layerCutOriginalBond_exists_compression_role_edges
    (edge : M.data.incidence.Edge) (parent child : M.data.incidence.Atom)
    (via : M.data.incidence.ParentVia edge parent child)
    (ordered : (M.data.layers.atomLayer child).1 < (M.data.layers.atomLayer parent).1) :
    ∃ run : Equation588MaximalEmptyRunCompression
        (layerCutExactRegularSequence parameters ell M representative)
        ((layerCutPushoutLineEquivOriginalLine parameters ell M representative).symm
          (M.data.incidence.lineOfEdge edge)),
      run.lower.1.1.1 = (M.data.layers.atomLayer child).1 ∧
        run.upper.1.1.1 = (M.data.layers.atomLayer parent).1 ∧
        ∀ role : Equation588MatchedEndRoleTag,
          M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative
            (equation588MaximalEmptyRunCompressionPortByRole run role)) = edge := by
  obtain ⟨run, layers, _⟩ := layerCutOriginalBond_existsUnique_compression
    parameters ell M representative edge parent child via ordered
  exact ⟨run, layers.1, layers.2, layerCutOriginalBond_compression_role_edges
    parameters ell M representative edge parent child via ordered run layers.1 layers.2⟩

end
end Boltzmann.HardSphere
