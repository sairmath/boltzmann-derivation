module

public import Boltzmann.Molecule.Section14RootBoundaryIso
public import Boltzmann.Molecule.Section14CanonicalInputCancellation
public import Boltzmann.Molecule.Section14TreeClassInvolution

/-!
# Actual regular integral values on the original non-descendant tree classes

Apply the paper's root boundary convention inside the original molecule,
choose its original intrinsic highest outsider, and use the proved natural
last schedule and presentations. The literal signed, normalized (14.1)
integral at the single root phase descends through the EXISTING unpointed
tree setoid. This constructs values from the existing retained kernel;
representative independence is proved rather than a supplied oracle.
Identification with the prescribed physical IN remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory RetainedFixedTopDisintegration FixedTopIsoVolume

noncomputable section

private abbrev boundary {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14NonDescendantTree ell cap n M) : LabeledMolecule :=
  M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom

private def selected {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14NonDescendantTree ell cap n M) : M.data.incidence.Atom :=
  M.section14CanonicalHighestOutside
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.outside

private theorem selectedNoParent {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14NonDescendantTree ell cap n M) :
    ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent (selected (M := M) tree) :=
  (M.data.incidence.section14_highest_outside_has_no_parent _ _
    (M.section14CanonicalHighestOutside_spec _ tree.outside)).2

private theorem boundaryNoParent {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14NonDescendantTree ell cap n M) :
    ∀ parent : M.data.incidence.Atom, ¬ (boundary (M := M) tree).data.incidence.Parent parent (selected (M := M) tree) := by
  intro parent related
  exact selectedNoParent tree parent
    ((M.section14RootBoundary_parent_iff tree.uniqueRoot tree.connected tree.hasAtom parent _).mp related)

private def termAt {d : ℕ} (M : LabeledMolecule) (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
    definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
    ∫ state, M.data.section14InputQ tau g state
      ∂retainedFixedTopKernel (M.section14CanonicalLastSchedule current noParent)
        M.wellFormed.linePathWellFormed M.section14CanonicalPresentations epsilon (fun _ => z)

private theorem termAt_congr {d : ℕ} (M : LabeledMolecule)
    {first second : M.data.incidence.Atom}
    (firstNoParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent first)
    (secondNoParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent second)
    (same : first = second) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (z : PhasePoint d) :
    termAt M first firstNoParent epsilon tau g z = termAt M second secondNoParent epsilon tau g z := by
  subst second
  rfl

private theorem termAt_iso {d : ℕ} {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (current : source.data.incidence.Atom)
    (sourceNoParent : ∀ parent : source.data.incidence.Atom, ¬ source.data.incidence.Parent parent current)
    (targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current))
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (z : PhasePoint d) :
    termAt source current sourceNoParent epsilon tau g z =
      termAt target (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent epsilon tau g z := by
  have fixedMap : fixedPhaseEquiv iso.dataIso.incidenceIso d
      (fun _ : FixedTopEdge source.data.incidence => z) =
      (fun _ : FixedTopEdge target.data.incidence => z) := by
    funext edge
    obtain ⟨original, rfl⟩ := (fixedEdgeEquiv iso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge target.data.incidence => PhasePoint d)
      (fixedEdgeEquiv iso.dataIso.incidenceIso)
      (fun _ : FixedTopEdge source.data.incidence => z) original
  have transported := iso.section14Canonical_signed_normalized_input_map root isRoot connected
    current sourceNoParent targetNoParent epsilon (fun _ => z) tau g
  simpa only [termAt, fixedMap] using transported

private theorem selected_map {ell cap n : ℕ} {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceTree : Section14NonDescendantTree ell cap n source)
    (targetTree : Section14NonDescendantTree ell cap n target) :
    iso.dataIso.incidenceIso.atomEquiv (selected (M := source) sourceTree) = selected (M := target) targetTree := by
  have rootMap := iso.section14RootAtom_map sourceTree.uniqueRoot targetTree.uniqueRoot
    sourceTree.connected targetTree.connected sourceTree.hasAtom targetTree.hasAtom
  have targetOutside : (target.data.incidence.atomFinset \ target.data.incidence.descendantsOf
      (iso.dataIso.incidenceIso.atomEquiv
        (source.section14RootAtom sourceTree.uniqueRoot sourceTree.connected sourceTree.hasAtom))).Nonempty := by
    rw [rootMap]
    exact targetTree.outside
  have mapped := iso.section14CanonicalHighestOutside_map
    (source.section14RootLine sourceTree.uniqueRoot) (source.section14RootLine_isRoot sourceTree.uniqueRoot)
    sourceTree.connected _ sourceTree.outside targetOutside
  simpa only [selected, rootMap] using mapped

/-- The actual regular signed (14.1) term after the paper's root convention,
evaluated at its one fixed phase. No realization record is supplied. -/
def LabeledMolecule.section14TreeRegularRootTerm {ell cap n : ℕ} (M : LabeledMolecule)
    (tree : Section14NonDescendantTree ell cap n M) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  termAt (boundary (M := M) tree) (selected (M := M) tree) (boundaryNoParent (M := M) tree) epsilon tau g z

/-- The actual regular root term is independent of the original tree
representative, including its end-boundary conversion and intrinsic choice. -/
theorem LabeledMoleculeIso.section14TreeRegularRootTerm_map
    {ell cap n d : ℕ} {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceTree : Section14NonDescendantTree ell cap n source)
    (targetTree : Section14NonDescendantTree ell cap n target)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (z : PhasePoint d) :
    source.section14TreeRegularRootTerm sourceTree epsilon tau g z =
      target.section14TreeRegularRootTerm targetTree epsilon tau g z := by
  let lifted := iso.section14RootBoundary sourceTree.noInitialLinks sourceTree.uniqueRoot
    targetTree.uniqueRoot sourceTree.connected targetTree.connected sourceTree.hasAtom targetTree.hasAtom
  have selectedMap : lifted.dataIso.incidenceIso.atomEquiv (selected (M := source) sourceTree) = selected (M := target) targetTree :=
    selected_map iso sourceTree targetTree
  have targetNoParent : ∀ parent : (boundary (M := target) targetTree).data.incidence.Atom,
      ¬ (boundary (M := target) targetTree).data.incidence.Parent parent
        (lifted.dataIso.incidenceIso.atomEquiv (selected (M := source) sourceTree)) := by
    intro parent related
    exact boundaryNoParent (M := target) targetTree parent (selectedMap ▸ related)
  have transported := termAt_iso lifted (source.section14RootLine sourceTree.uniqueRoot)
    (source.section14RootLine_isRoot sourceTree.uniqueRoot)
    (source.section14RootBoundary_connected sourceTree.uniqueRoot sourceTree.connected sourceTree.hasAtom)
    (selected (M := source) sourceTree) (boundaryNoParent (M := source) sourceTree) targetNoParent epsilon tau g z
  exact transported.trans (termAt_congr (boundary (M := target) targetTree) targetNoParent
    (boundaryNoParent (M := target) targetTree) selectedMap epsilon tau g z)

/-- Actual regular integral values on the original unpointed tree quotient.
The lift uses the proved representative law, not an integral-valued oracle. -/
def section14RegularTreeClassIntegral {ell cap n d : ℕ}
    (moleculeClass : Section14NonDescendantTreeClass ell cap n)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  Quotient.lift
    (fun representative => representative.1.section14TreeRegularRootTerm representative.2 epsilon tau g z)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact iso.section14TreeRegularRootTerm_map source.2 target.2 epsilon tau g z)
    moleculeClass

end

end Boltzmann.Molecule
