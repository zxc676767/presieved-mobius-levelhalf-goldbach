import Lake
open Lake DSL

package «presieved_mobius_levelhalf_goldbach» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.15.0"

@[default_target]
lean_lib «Paper7Verification» where
  srcDir := "src"
  roots := #[`VerifyPaper7Axioms]
