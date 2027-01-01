module

public import SharpSteinitz.TreeSpec

@[expose] public section

namespace SharpSteinitz

/-- The embedding of a pure coefficient error into the augmented space. -/
def coeffInclusion (m k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin (m + k) → ℝ) where
  toFun z := augJoin 0 z
  map_add' x y := by simpa using augJoin_add (0 : Fin m → ℝ) 0 x y
  map_smul' a z := by simpa using augJoin_smul a (0 : Fin m → ℝ) z

theorem hatInterp_linear_map {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (h : DyadicScale) (f : ℝ → E) (s : ℝ) :
    hatInterp h (fun t => L (f t)) s = L (hatInterp h f s) := by
  cases h with
  | zero => rfl
  | dyadic j => simp only [hatInterp, hatInterpDyadic, map_sum, map_smul]

/-- Subtracting at the origin commutes with every mesh operator, including
the identity on the final band. This permits one subtraction at the root. -/
theorem hatInterp_sub_origin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : DyadicScale) (f : ℝ → E) (s : ℝ) :
    hatInterp h (fun t => f t - f 0) s = hatInterp h f s - hatInterp h f 0 := by
  cases h with
  | zero => rfl
  | dyadic j =>
    have he : hatInterpDyadic j f 0 = f 0 := by
      simpa [dyadicNode] using hatInterpDyadic_at_node j f ⟨0, by positivity⟩
    simp only [hatInterp, he, hatInterpDyadic_eq_cell, smul_sub]
    module

namespace NodeCore

variable {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)

/-- Lifted quotient error at a node with signed indicator errors a. -/
noncomputable def liftedError (a : Fin inp.n_v → ℝ) : Fin inp.m → ℝ :=
  core.S (∑ j, a j • core.coord (inp.cols j))

theorem liftedError_mod (a : Fin inp.n_v → ℝ) :
    core.liftedError a - ∑ j, a j • inp.cols j ∈ inp.K := by
  have mem : ∑ j, a j • inp.cols j ∈ inp.H :=
    inp.H.sum_mem fun j _ => inp.H.smul_mem _ (inp.hcols_H j)
  simpa only [liftedError, map_sum, map_smul] using core.hS_mod _ mem

theorem root_error {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    (root : NodeCore d (rootNodeInput hd hn v hv)) (t : Fin n → ℝ) (s : ℝ) :
    root.liftedError (fun j => (if t j ≤ s then (1 : ℝ) else 0) - s) =
      trackingVec v t s := by
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (root.liftedError_mod _))

noncomputable def zError (a : Fin inp.n_v → ℝ) : Fin core.data.k → ℝ :=
  ∑ j, a j • (fun i => core.data.Z i j)

noncomputable def bandError (a : Fin inp.n_v → ℝ) (β : Fin core.D.numBands) :
    Fin core.data.k → ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => core.data.groupOf j ∈ (core.D.bands β).groups),
    a j • (fun i => core.data.Z i j)

theorem zError_partition (a : Fin inp.n_v → ℝ) :
    core.zError a = ∑ β, core.bandError a β := by
  let g := fun j => core.D.bandOf (core.data.groupOf j)
  have hiff (j : Fin inp.n_v) (β : Fin core.D.numBands) :
      core.data.groupOf j ∈ (core.D.bands β).groups ↔ g j = β := by
    have hmem := core.D.mem_bandOf (core.data.groupOf j)
    constructor
    · intro h
      by_contra hne
      exact Finset.disjoint_left.mp (core.D.band_disj _ _ hne) hmem h
    · rintro rfl; exact hmem
  unfold zError bandError
  simp only [hiff]
  exact (Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _) _).symm

noncomputable def outputMap := core.S.comp core.Ymat.mulVecLin

/-- The two terms in the small node residual: the extraction error and the
difference between the implemented profile changes and the prescribed action. -/
noncomputable def residual (a b : Fin inp.n_v → ℝ) (c : Fin core.data.k → ℝ) : Fin inp.m → ℝ :=
  core.S (∑ j, a j • (fun i => core.data.E i j)) + core.outputMap (core.zError (a - b) - c)

theorem liftedError_split (a b : Fin inp.n_v → ℝ) (c : Fin core.data.k → ℝ) :
    core.liftedError a = core.outputMap c + core.residual a b c +
      ∑ β, core.outputMap (core.bandError b β) := by
  have hx (j : Fin inp.n_v) :
      core.coord (inp.cols j) = core.Ymat.mulVecLin (fun i => core.data.Z i j) +
        (fun i => core.data.E i j) := by
    ext i
    simpa only [Pi.add_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, core.hY_eq]
      using core.data.factor j i
  have hsub : core.zError (a - b) = core.zError a - core.zError b := by
    simp only [zError, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [← map_sum, ← core.zError_partition, residual, hsub, map_sub, map_sub]
  have hbase : core.liftedError a = core.outputMap (core.zError a) +
      core.S (∑ j, a j • (fun i => core.data.E i j)) := by
    simp only [liftedError, hx, smul_add, Finset.sum_add_distrib, map_add, outputMap,
      LinearMap.comp_apply, zError, map_sum, map_smul]
  rw [hbase]
  abel

/-- Node identity with clipping and refill. Here a and b are respectively
the errors against incoming and implemented profiles at s. The preliminary
coefficient table is p. Its decomposition into w, u and y is required
before interpolation, so each child is used with coefficient one. -/
theorem node_identity (a b : Fin inp.n_v → ℝ) (c : Fin core.data.k → ℝ)
    (scale : Fin core.D.numBands → DyadicScale)
    (p : Fin core.D.numBands → ℝ → Fin core.data.k → ℝ)
    (w u y : Fin core.D.numBands → ℝ → Fin (inp.m + core.data.k) → ℝ)
    (hchild : ∀ β t, augJoin (0 : Fin inp.m → ℝ) (p β t) = w β t + u β t + y β t)
    (s : ℝ) :
    core.liftedError a = core.outputMap c + core.residual a b c +
      ∑ β, augPhi core.S core.Ymat
        (hatInterp (scale β) (fun t => w β t + u β t + y β t) s +
          augJoin (0 : Fin inp.m → ℝ) (core.bandError b β - hatInterp (scale β) (p β) s)) := by
  rw [core.liftedError_split a b c]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  have hw : (fun t => w β t + u β t + y β t) =
      (fun t => coeffInclusion inp.m core.data.k (p β t)) := funext fun t => (hchild β t).symm
  rw [hw, hatInterp_linear_map]
  change _ = augPhi core.S core.Ymat
    (coeffInclusion inp.m core.data.k _ + coeffInclusion inp.m core.data.k _)
  rw [← map_add, add_sub_cancel]
  change _ = augPhi core.S core.Ymat (augJoin (0 : Fin inp.m → ℝ) (core.bandError b β))
  rw [augPhi_augJoin, zero_add]
  rfl

theorem output_preserved (z : Fin (inp.m + core.data.k) → ℝ) :
    core.Ehat.V.mulVec z = inp.E.V.mulVec (augPhi core.S core.Ymat z) := by
  rw [core.hEhat_eq]
  simp only [augExtSpace, ← Matrix.mulVec_mulVec, augPhiMat_mulVec]

end NodeCore
end SharpSteinitz
