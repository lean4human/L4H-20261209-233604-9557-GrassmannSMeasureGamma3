-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation

private theorem gmul_eq : GrassmannSMeasure.gmul =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.gmul := rfl

private theorem ginv_eq : GrassmannSMeasure.ginv =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.ginv := rfl

private theorem unitC_eq : GrassmannSMeasure.unitC =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.unitC := rfl

private theorem pick_eq : GrassmannSMeasure.pick =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.pick := rfl

private theorem pack_eq : GrassmannSMeasure.pack =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.pack := rfl

private theorem ratio_eq : GrassmannSMeasure.ratio =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.ratio := rfl

private theorem evenOut_eq : GrassmannSMeasure.evenOut =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.evenOut := by
  funext a b z
  unfold GrassmannSMeasure.evenOut
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.evenOut
  rw [gmul_eq, ginv_eq, unitC_eq, pick_eq, ratio_eq]

private theorem oddOut_eq : GrassmannSMeasure.oddOut =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.oddOut := by
  funext z
  unfold GrassmannSMeasure.oddOut
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.oddOut
  rw [gmul_eq, pick_eq, ratio_eq]

private theorem F_eq : GrassmannSMeasure.F =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.F := by
  funext a b z
  unfold GrassmannSMeasure.F D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.F
  rw [pack_eq, evenOut_eq, oddOut_eq]

private theorem jacobian_eq : GrassmannSMeasure.jacobian =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.jacobian := by
  funext a b z
  unfold GrassmannSMeasure.jacobian
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.jacobian
  rw [F_eq]

private theorem m_eq : GrassmannSMeasure.m =
    D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.m := rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Algebra.GrassmannEntwiningMeasureRefutation.result
  intro z hz
  have h1 := h z hz
  rw [jacobian_eq, m_eq, F_eq] at h1
  exact h1
