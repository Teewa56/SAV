import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

package «sav» where

@[default_target]
lean_lib SAV where
  roots := #[`SAV.LemmaM, `SAV.ConcreteBlend, `SAV.BlendError, `SAV.ShapeBounds,
    `SAV.DerivativeIdentity, `SAV.BernsteinPolynomial, `SAV.SwapSafety,
    `SAV.Piecewise, `SAV.RealBernstein, `SAV.Uint256Arithmetic,
    `SAV.FeeSoundness, `SAV.CertificateSoundness, `SAV.SwapSearch,
    `SAV.HookRefinement]
