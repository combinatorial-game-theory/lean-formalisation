.PHONY: import_graph.dot
import_graph.dot:
	lake exe graph

import_graph.pdf: import_graph.dot
	dot import_graph.dot -Tpdf > import_graph.pdf
