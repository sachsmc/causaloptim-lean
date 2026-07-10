import Lake
open Lake DSL

package «CausalOptim» where
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`
  ]

-- doc-gen4 API documentation, built only in dev mode:
--   lake -R -Kenv=dev build CausalOptim:docs
meta if get_config? env = some "dev" then
require «doc-gen4» from git "https://github.com/leanprover/doc-gen4" @ "v4.31.0"

-- Verso, for the literate-programming website (`lake query :literateHtml`).
require verso from git
  "https://github.com/leanprover/verso" @ "v4.31.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.31.0"

-- NOTE: the strong-LP-duality dependency madvorak/duality was dropped when
-- the project moved past Lean v4.18.0 (its latest release is pinned there).
-- Re-add it for the vertex-enumeration form of the bounds once a release
-- supporting a current toolchain exists.

@[default_target]
lean_lib «CausalOptim» where
  -- add any library configuration options here
