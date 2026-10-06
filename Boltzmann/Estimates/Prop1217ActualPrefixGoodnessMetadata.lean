module

public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData
public import Boltzmann.Estimates.Prop1217ActualInheritedLinkReader

/-!
# Actual prefix metadata for Definition 9.4

The existing physical prefix reader restricts links to genuine inherited
bottom ends and reads layers at retained original atoms.  Original bottom
link and layer identities therefore imply the actual Definition 9.4
metadata on every target edge and atom.  The supplied D and its transported
reader are unchanged; no inherited-link replacement record is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every link of the SAME physical prefix reader is an actual target
initial link, not merely an arbitrary relation on target edges. -/
theorem q1217_actual_prefix_linksEdges
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (original : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (e f : target.incidence.Edge)
    (linked : (q1218_actual_prefix_splittingData trace D).initialLink e f) :
    LinksEdges target.links e f := by
  obtain ⟨first, second, firstEdge, secondEdge, _oldLink⟩ := linked
  subst e
  subst f
  exact (q1217_linksEdges_bottom_iff trace.target_wellFormed.linePathWellFormed target.links first second).mpr
    ((q1218_actual_prefix_splittingData_originalLinks trace D original first second).mp ⟨first, second, rfl, rfl, _oldLink⟩)

/-- The SAME physical prefix reader has the target's actual atom layers,
derived from the original layer identities and the real retained atoms. -/
theorem q1217_actual_prefix_layer_reader
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (original : ∀ n : source.incidence.Atom, D.layer n = (source.layers.atomLayer n).val)
    (n : target.incidence.Atom) :
    (q1218_actual_prefix_splittingData trace D).layer n = (target.layers.atomLayer n).val := by
  obtain ⟨_bounds, reader⟩ := trace.atomLayer_retainedAtomEmbedding
  change D.layer (trace.retainedAtomEmbedding n) = _
  rw [original]
  have same := congrArg Subtype.val (reader n)
  simpa only [AtomLayer.val_cast] using same.symm

end Boltzmann.HardSphere
