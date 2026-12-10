import Mathlib

-- Definitions adapted from the pinned TrureTuring statement of the quintic case.

/-- The source's complex space of traceless matrices. -/
abbrev TierzTracelessV := ↥(LieAlgebra.SpecialLinear.sl (Fin 4) ℂ)
abbrev TierzTracelessE := ExteriorAlgebra ℂ TierzTracelessV

/-- The traceless part of the matrix-unit creator. -/
noncomputable def tierzCreatorVec (i j : Fin 4) : TierzTracelessV :=
  ⟨Matrix.single i j 1 - (if i = j then (1 / 4 : ℂ) else 0) •
    (1 : Matrix (Fin 4) (Fin 4) ℂ), by
    change Matrix.trace (Matrix.single i j (1 : ℂ) -
      (if i = j then (1 / 4 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 0
    by_cases h : i = j
    · subst j
      simp only [Matrix.trace_sub, Matrix.trace_single_eq_same,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      norm_num
    · simp only [if_neg h, zero_smul, sub_zero, Matrix.trace_single_eq_of_ne i j (1 : ℂ) h]⟩

/-- The actual traceless creator matrix. -/
noncomputable def tierzCreatorMatrix : Matrix (Fin 4) (Fin 4) TierzTracelessE :=
  fun i j => ExteriorAlgebra.ι ℂ (tierzCreatorVec i j)

/-- The degree-five differential element. -/
noncomputable def tierzSupercharge : TierzTracelessE := Matrix.trace (tierzCreatorMatrix ^ 5)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
private theorem tierzOddInvolute {a : ExteriorAlgebra ℂ U}
    (ha : a ∈ ExteriorAlgebra.exteriorPower ℂ 5 U) : CliffordAlgebra.involute a = -a :=
  CliffordAlgebra.involute_eq_of_mem_odd
    (Submodule.mem_iSup_of_mem ⟨5, by decide⟩ ha)
private theorem tierzOddComm (a : ExteriorAlgebra ℂ U)
    (ha : a ∈ ExteriorAlgebra.exteriorPower ℂ 5 U) (x : ExteriorAlgebra ℂ U) :
    x * a = a * CliffordAlgebra.involute x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι v =>
    have hoa : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ U) 1 :=
      Submodule.mem_iSup_of_mem ⟨5, by decide⟩ ha
    have hov := CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ U) v
    have h := CliffordAlgebra.map_mul_map_eq_neg_of_isOrtho_of_mem_evenOdd_one
      (QuadraticMap.Isometry.id (0 : QuadraticForm ℂ U))
      (QuadraticMap.Isometry.id (0 : QuadraticForm ℂ U))
      (fun _ _ => .all _ _) (ExteriorAlgebra.ι ℂ v) a hov hoa
    simpa only [CliffordAlgebra.map_id,AlgHom.id_apply,neg_mul,
      CliffordAlgebra.involute_ι,mul_neg] using h
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, hx, hy, mul_add]
private theorem tierzOddSquare (a : ExteriorAlgebra ℂ U)
    (ha : a ∈ ExteriorAlgebra.exteriorPower ℂ 5 U) : a * a = 0 := by
  have h := tierzOddComm a ha a
  have ht := tierzOddInvolute ha
  rw [ht, mul_neg] at h
  have h2 : (2 : ℂ) • (a * a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem tierzMatrixPowerHom (n : ℕ) (i j : Fin 4) :
    (tierzCreatorMatrix ^ n) i j ∈ ExteriorAlgebra.exteriorPower ℂ n TierzTracelessV := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j
    · simp only [pow_zero, Matrix.one_apply, if_pos h]
      exact Submodule.algebraMap_mem (R := ℂ) 1
    · simp only [pow_zero, Matrix.one_apply, if_neg h]
      exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Submodule.sum_mem
    intro k hk
    change _ ∈
      LinearMap.range (ExteriorAlgebra.ι ℂ : TierzTracelessV →ₗ[ℂ] TierzTracelessE) ^ (n + 1)
    rw [pow_succ]
    exact Submodule.mul_mem_mul (ih i k) (LinearMap.mem_range_self _ _)
private theorem tierzSuperchargeHom : tierzSupercharge ∈ ExteriorAlgebra.exteriorPower ℂ 5 TierzTracelessV := by
  change Matrix.trace (tierzCreatorMatrix ^ 5) ∈ _
  rw [Matrix.trace]
  exact Submodule.sum_mem _ (fun i _ => tierzMatrixPowerHom 5 i i)
private theorem tierzSuperchargeSq : tierzSupercharge * tierzSupercharge = 0 :=
  tierzOddSquare tierzSupercharge tierzSuperchargeHom
/-- The span of all four traceless diagonal creators. -/
noncomputable def TierzDiagonal : Submodule ℂ TierzTracelessV :=
  Submodule.span ℂ (Set.range (fun i : Fin 4 => tierzCreatorVec i i))
abbrev TierzDiagonalE := ExteriorAlgebra ℂ TierzDiagonal
/-- The exterior algebra map induced by the diagonal inclusion. -/
noncomputable def tierzDiagonalInclusion : TierzDiagonalE →ₐ[ℂ] TierzTracelessE :=
  ExteriorAlgebra.map TierzDiagonal.subtype
noncomputable instance : Module TierzDiagonalE TierzTracelessE :=
  tierzDiagonalInclusion.toRingHom.toModule
/-- Right multiplication by the source's differential element. -/
noncomputable def tierzDifferential : TierzTracelessE →ₗ[TierzDiagonalE] TierzTracelessE where
  toFun x := x * tierzSupercharge
  map_add' x y := add_mul x y tierzSupercharge
  map_smul' r x := mul_assoc (tierzDiagonalInclusion r) x tierzSupercharge
/-- The cycles of the degree-five traceless complex. -/
noncomputable def TierzTracelessCycles : Submodule TierzDiagonalE TierzTracelessE :=
  LinearMap.ker tierzDifferential
/-- The square-zero differential with its codomain restricted to cycles. -/
noncomputable def tierzDifferentialToCycles :
    TierzTracelessE →ₗ[TierzDiagonalE] TierzTracelessCycles :=
  tierzDifferential.codRestrict TierzTracelessCycles (fun x => by
    change (x * tierzSupercharge) * tierzSupercharge = 0
    rw [mul_assoc, tierzSuperchargeSq, mul_zero])
/-- The cohomology of the traceless complex, carrying the diagonal action. -/
noncomputable def TierzTracelessCohomology :=
  TierzTracelessCycles ⧸ LinearMap.range tierzDifferentialToCycles
noncomputable instance : AddCommGroup TierzTracelessCohomology :=
  inferInstanceAs (AddCommGroup (TierzTracelessCycles ⧸ LinearMap.range tierzDifferentialToCycles))
noncomputable instance : Module TierzDiagonalE TierzTracelessCohomology :=
  inferInstanceAs (Module TierzDiagonalE
    (TierzTracelessCycles ⧸ LinearMap.range tierzDifferentialToCycles))

/-- Freeness of the traceless cohomology as a module over the diagonal exterior algebra. -/
def wishpool_target_prop : Prop :=
  Module.Free TierzDiagonalE TierzTracelessCohomology
