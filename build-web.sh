#!/bin/bash

# Builds the project's website: the Verso literate book plus doc-gen4 API
# documentation, assembled into _site/ for GitHub Pages.

set -euo pipefail

lake exe cache get
lake build
lake -R -Kenv=dev build CausalOptim:docs

SITE_PATH="$(lake query :literateHtml)"
echo "Literate site generated at: $SITE_PATH"

rm -rf _site
mkdir -p _site
cp -r "$SITE_PATH/." _site
cp -r .lake/build/doc _site/docs
find _site/docs -name "*.trace" -delete
find _site/docs -name "*.hash" -delete

echo "Site assembled in _site/ — preview with: python3 -m http.server 8000 -d _site"
