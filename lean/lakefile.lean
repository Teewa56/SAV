import Lake
open Lake DSL

package «sav» where

@[default_target]
lean_lib SAV where
  roots := #[`SAV.LemmaM, `SAV.ConcreteBlend, `SAV.BlendError, `SAV.ShapeBounds,
    `SAV.DerivativeIdentity, `SAV.BernsteinPolynomial, `SAV.SwapSafety,
    `SAV.Piecewise]
