import Dec03.IntegerCapCore
import Cloud.Late.Core
import Cloud.Joint.Rotation

open MoserWorm WormCoverage FifthStrict FifthStrict.CircleChart
open FifthStrict.IntegerCaps FifthGridSupport
open scoped ENNReal

namespace Cloud.Joint.Cover

inductive Tree where
  | cap (c : IntegerCaps.Triple)
  | joint
  | fork (left right : Tree)

def jointAt (d : CutData) (h : Fin 2) (k : Fin 4) (i z : ℤ) : Prop :=
  ∀ (p : Placement) (g : ℂ ≃ᵢ ℂ) (t : ℝ) (b : ℂ),
    Endpoint.NativeInside p d.native → normArea5 p g ≤ U4 →
    (∀ v ∈ d.core.toList, planeG v ∈ normHull5 p g) →
    (∀ x, g x = unitParam t * (turn k * flip (h.val=1) x) + b) →
    (i:ℝ) ≤ (z:ℝ)*t → (z:ℝ)*t ≤ (i:ℝ)+1 → False

def accepted (d : CutData) (h : Fin 2) (k : Fin 4) : Tree → ℤ → ℤ → Prop
  | .cap q,i,z =>
      verifies q h k i z = true ∧ wallOf q.a ∈ coreWalls d.core ∧
      wallOf q.b ∈ coreWalls d.core ∧ wallOf q.c ∈ coreWalls d.core
  | .joint,i,z => jointAt d h k i z
  | .fork l r,i,z => accepted d h k l (2*i) (2*z) ∧ accepted d h k r (2*i+1) (2*z)

noncomputable def chartShift (h : Fin 2) (k : Fin 4) (t : ℝ) (b : ℂ) : ℂ :=
  unitParam t * (turn k * flip (h.val=1) (toPlane FifthGridWitness.center)) + b

private theorem probe_of_wall (e : Probe) (g : ℂ ≃ᵢ ℂ) (h : Fin 2) (k : Fin 4)
    (t : ℝ) (b : ℂ)
    (rigid : ∀ x, g x = unitParam t * (turn k * flip (h.val=1) x) + b)
    (hw : Holds (wallOf e) (g (FifthGridPlaced.point e.vertex))) :
    Permitted e h k t (10000000*(chartShift h k t b).re) (10000000*(chartShift h k t b).im) := by
  unfold Holds at hw
  rw [rigid,placed_point_chart] at hw
  let B := chartShift h k t b
  change (e.nx:ℝ)*(10000000*(unitParam t*(chartComplex h k e.vertex / 10000000)+B).re) +
    (e.ny:ℝ)*(10000000*(unitParam t*(chartComplex h k e.vertex / 10000000)+B).im) ≤ e.bound at hw
  rw [←FifthCapGeometry.position_x,←FifthCapGeometry.position_y] at hw
  have nz : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  unfold Permitted
  calc
    _ = ((e.nx:ℝ)*FifthCapRows.xx h k e.vertex t (10000000*B.re) +
       (e.ny:ℝ)*FifthCapRows.yy h k e.vertex t (10000000*B.im))*(1+t^2) := by
         simp only [dot,quarterDot,FifthCapRows.xx,FifthCapRows.yy]
         push_cast
         field_simp
         ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

theorem cap_bound {d : CutData} (geometry : provesCore d = true)
    (p : Placement) (g : ℂ ≃ᵢ ℂ) (small : normArea5 p g ≤ U4)
    (core : ∀ v ∈ d.core.toList, planeG v ∈ normHull5 p g)
    (wall : Wall) (inWalls : wall ∈ coreWalls d.core) (x : ℂ) (inHull : x ∈ normHull5 p g) :
    Holds wall x := by
  obtain ⟨mapped,valid⟩ := Bool.and_eq_true_iff.mp geometry
  rw [←of_decide_eq_true mapped] at inWalls
  obtain ⟨cert,hc,rfl⟩ := List.mem_map.mp inWalls
  have cmp : U4 ≤ gridBudget := by
    convert grid_above using 1 <;> norm_num [gridBudget,ceilingGrid]
  have upper : MeasureTheory.volume (normHull5 p g) ≤ ENNReal.ofReal gridBudget := by
    rw [←normArea_volume]
    exact ENNReal.ofReal_le_ofReal (small.trans cmp)
  exact wall_sound ((List.all_eq_true.mp valid) cert hc) (normHull5_convex p g) core upper x inHull

theorem impossible (d : CutData) (geometry : provesCore d = true)
    (p : Placement) (g : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p d.native)
    (small : normArea5 p g ≤ U4)
    (core : ∀ v ∈ d.core.toList, planeG v ∈ normHull5 p g)
    (h : Fin 2) (k : Fin 4) (t : ℝ) (b : ℂ)
    (rigid : ∀ x, g x = unitParam t * (turn k * flip (h.val=1) x) + b)
    (tree : Tree) (i z : ℤ) (ok : accepted d h k tree i z)
    (tl : (i:ℝ) ≤ (z:ℝ)*t) (tu : (z:ℝ)*t ≤ (i:ℝ)+1) : False := by
  induction tree generalizing i z with
  | joint => exact ok p g t b inside small core rigid tl tu
  | cap q =>
    obtain ⟨test,wa,wb,wc⟩ := ok
    have fitting (e : Probe) (listed : wallOf e ∈ coreWalls d.core) :
        Permitted e h k t (10000000*(chartShift h k t b).re) (10000000*(chartShift h k t b).im) :=
      probe_of_wall e g h k t b rigid (cap_bound geometry p g small core _ listed _
        (FifthGridRigid.in_convex_container g _ (normHull5_convex p g)
          (fun x hx => worm_subset5 p g ⟨x,hx,rfl⟩) e.vertex))
    exact incompatible q h k i z test t _ _ tl tu (fitting _ wa) (fitting _ wb) (fitting _ wc)
  | fork l r il ir =>
    by_cases mid : 2*((z:ℝ)*t) ≤ 2*(i:ℝ)+1
    · exact il (2*i) (2*z) ok.1 (by push_cast; linarith) (by push_cast; linarith)
    · exact ir (2*i+1) (2*z) ok.2 (by push_cast; linarith) (by push_cast; linarith)

theorem reaches (d : CutData) (e : PlacementEvidence) (placement : placementOK d e = true)
    (geometry : provesCore d = true) (trees : Fin 2 → Fin 4 → Tree)
    (charts : ∀ h k, accepted d h k (trees h k) 0 1) :
    FifthStrict.CloudLate.Reaches d.native := by
  intro p g inside
  left
  by_contra! small
  obtain ⟨hand,k,t,b,tl,tu,rigid⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0, by cases hand <;> decide⟩
  have hh : decide (h.val=1) = hand := by cases hand <;> simp [h]
  have r : ∀ x, g x = unitParam t * (turn k * flip (h.val=1) x) + b := by simpa [hh] using rigid
  exact impossible d geometry p g inside small (core_inside placement p g inside)
    h k t b r (trees h k) 0 1 (charts h k) (by simpa using tl) (by simpa using tu)

#print axioms reaches
end Cloud.Joint.Cover

