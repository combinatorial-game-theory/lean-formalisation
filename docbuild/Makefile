.PHONY: docs
docs:
	DOCGEN_SRC=file MATHLIB_NO_CACHE_ON_UPDATE=1 lake build CombinatorialGames:docs

.PHONY: serve
serve:
	env -C .lake/build/doc nix shell nixpkgs#python3 -c python -m http.server
