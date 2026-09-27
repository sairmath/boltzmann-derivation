# Explanation batch 503: the actual same-line lower-to-upper crossing bond

An original particle line meeting the lower and upper thin layers has a certified sub-traversal from the lower atom toward the upper atom; the reverse ordering contradicts original parent thin order. Along that traversal, take the first step leaving the lower thin layer. Its parent is no higher than the selected upper atom. If the line misses the strict middle, this parent must be exactly in the upper thin layer.

The resulting edge is the actual ParentVia bond of that traversal, with the original line owner and original child/parent endpoints. The actual view’s empty deletion set ensures no intermediate atom is omitted. No same-line bond, entry-path, simple-graph or no-parallel-bond certificate is assumed. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Isolated public audit passes with only propext, Classical.choice and Quot.sound.
