import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Determinant

/- The real coefficient map of equation (18) in arXiv:2311.18673v1.
   The definitions follow the fixed TrureTuring statement. -/
abbrev GrassmannSMeasure.Mon := Finset (Fin 3)
abbrev GrassmannSMeasure.G := ExteriorAlgebra ℝ (Fin 3 → ℝ)
abbrev GrassmannSMeasure.C := GrassmannSMeasure.Mon → ℝ
abbrev GrassmannSMeasure.X := (GrassmannSMeasure.Mon × Fin 4) → ℝ

noncomputable def GrassmannSMeasure.monomialBasis :
    Module.Basis GrassmannSMeasure.Mon ℝ GrassmannSMeasure.G :=
  (Pi.basisFun ℝ (Fin 3)).ExteriorAlgebra

noncomputable def GrassmannSMeasure.coord :
    GrassmannSMeasure.G ≃ₗ[ℝ] GrassmannSMeasure.C :=
  GrassmannSMeasure.monomialBasis.equivFun

noncomputable def GrassmannSMeasure.unitC : GrassmannSMeasure.C :=
  GrassmannSMeasure.coord 1

noncomputable def GrassmannSMeasure.gmul (u v : GrassmannSMeasure.C) : GrassmannSMeasure.C :=
  GrassmannSMeasure.coord (GrassmannSMeasure.coord.symm u * GrassmannSMeasure.coord.symm v)

/-- Inversion of an even element with nonzero scalar coefficient. -/
noncomputable def GrassmannSMeasure.ginv (u : GrassmannSMeasure.C) : GrassmannSMeasure.C :=
  (u ∅)⁻¹ • GrassmannSMeasure.unitC -
    ((u ∅)⁻¹)^2 • (u - (u ∅) • GrassmannSMeasure.unitC)

/-- Take the coefficients of parity p in slot j. -/
noncomputable def GrassmannSMeasure.pick (p : ℕ) (j : Fin 4) :
    GrassmannSMeasure.X →L[ℝ] GrassmannSMeasure.C :=
  ContinuousLinearMap.pi fun s =>
    if s.card % 2 = p then ContinuousLinearMap.proj (s, j) else 0

def GrassmannSMeasure.pack (e o : Fin 4 → GrassmannSMeasure.C) : GrassmannSMeasure.X :=
  fun i => if i.1.card % 2 = 0 then e i.2 i.1 else o i.2 i.1

noncomputable def GrassmannSMeasure.ratio (z : GrassmannSMeasure.X) : GrassmannSMeasure.C :=
  GrassmannSMeasure.gmul (GrassmannSMeasure.pick 0 2 z)
    (GrassmannSMeasure.ginv (GrassmannSMeasure.pick 0 0 z))

noncomputable def GrassmannSMeasure.evenOut (a b : ℝ) (z : GrassmannSMeasure.X) :
    Fin 4 → GrassmannSMeasure.C :=
  let gmul := GrassmannSMeasure.gmul
  let ginv := GrassmannSMeasure.ginv
  let unitC := GrassmannSMeasure.unitC
  let x1 := GrassmannSMeasure.pick 0 0 z
  let x2 := GrassmannSMeasure.pick 0 1 z
  let y1 := GrassmannSMeasure.pick 0 2 z
  let y2 := GrassmannSMeasure.pick 0 3 z
  let chi1 := GrassmannSMeasure.pick 1 0 z
  let chi2 := GrassmannSMeasure.pick 1 1 z
  let psi1 := GrassmannSMeasure.pick 1 2 z
  let psi2 := GrassmannSMeasure.pick 1 3 z
  ![gmul (gmul (gmul y1 y1) (unitC + gmul chi1 psi2)) (ginv (b • x1))
      + b⁻¹ • gmul y1 (y2 - a • unitC - gmul psi1 psi2),
    b • ginv y1, x1, a • unitC + gmul x1 x2 - GrassmannSMeasure.ratio z + gmul chi1 chi2]

noncomputable def GrassmannSMeasure.oddOut (z : GrassmannSMeasure.X) :
    Fin 4 → GrassmannSMeasure.C :=
  let pick := GrassmannSMeasure.pick
  let gmul := GrassmannSMeasure.gmul
  let ratio := GrassmannSMeasure.ratio z
  ![pick 1 2 z - gmul ratio (pick 1 0 z), pick 1 3 z,
    pick 1 0 z, pick 1 1 z + gmul ratio (pick 1 3 z)]

noncomputable def GrassmannSMeasure.F (a b : ℝ) (z : GrassmannSMeasure.X) :
    GrassmannSMeasure.X :=
  GrassmannSMeasure.pack (GrassmannSMeasure.evenOut a b z) (GrassmannSMeasure.oddOut z)

def GrassmannSMeasure.domain (z : GrassmannSMeasure.X) : Prop :=
  z (∅, 0) ≠ 0 ∧ z (∅, 2) ≠ 0

noncomputable def GrassmannSMeasure.m (z : GrassmannSMeasure.X) : ℝ := (z (∅, 2) ^ 3)⁻¹

noncomputable def GrassmannSMeasure.jacobian (a b : ℝ) (z : GrassmannSMeasure.X) : ℝ :=
  LinearMap.det (fderiv ℝ (GrassmannSMeasure.F a b) z).toLinearMap

/-- The measure-preservation conjecture for the real Γ(3) coefficient map S at (1, 2). -/
def wishpool_target_prop : Prop :=
  ∀ z : GrassmannSMeasure.X, GrassmannSMeasure.domain z →
    GrassmannSMeasure.jacobian 1 2 z =
      GrassmannSMeasure.m z / GrassmannSMeasure.m (GrassmannSMeasure.F 1 2 z)
