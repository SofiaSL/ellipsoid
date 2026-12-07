import refactor.graph_matrices.gaussian
import refactor.graph_matrices.shape
import refactor.graph_matrices.partition
import refactor.graph_matrices.overlap
import refactor.graph_matrices.product
import refactor.graph_matrices.moments
import refactor.graph_matrices.norm
import refactor.graph_matrices.deficit
import refactor.graph_matrices.bookkeeping
import refactor.graph_matrices.combination
import refactor.graph_matrices.counting
import refactor.graph_matrices.separator

/-!
# The graph-matrix library

Import this module to get the whole library except the bridges to the main development
(`examples`, `bridges`, `linear_maps`) and the norm bound built on them (`norm_bound`, `parity`,
`bipartite_norm`), which import parts of it. See `refactor/graph_matrices/README.md` for an
overview and `refactor/graph_matrices.md` for the design.
-/
