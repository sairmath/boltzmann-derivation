# Explanation batch 288: literal auxiliary incidence-forest count

In a finite bipartite incidence forest, two distinct segment neighbours at each atom inject two copies of the atom set into the edge set. The forest edge bound then gives number of atoms <= number of labels. The finite forest bound is proved by extending to a spanning tree (with the empty case separate), and the injection retains atom and label vertex types so the two orientations cannot be confused.

Restricting original lower atoms and original maximal-segment labels embeds their incidence graph injectively into the previously proved source lower incidence forest. Thus any such actual atom family, with two displayed distinct segment supports in the label family, has cardinality bounded by that label family. No acyclicity of an abstract auxiliary graph, matching, numerical gain or final count is assumed; source acyclicity comes from the literal lower bond forest.

Target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets; both registered declarations use std3 only. Deriving internal and boundary edge budgets for the exact M2 and L1 is next. Full13.2/13.3 and original13.13/13.23 remain open.
