/- Set-valued strengthening of the archived Keller / MoserWorm normalization.
   The underlying Keller library is copyright Ethan Keller, Apache-2.0. -/
import Strictness
open Set MeasureTheory Complex MoserWorm
namespace FifthStrict
noncomputable def normArea5 (p : Placement) (w : ℂ ≃ᵢ ℂ) : ℝ :=
  (volume (convexHull ℝ (placedVertices p ∪ w '' {z | z ∈ wormVertices}))).toReal

/-- A shared change of world frame transports the fifth motion as well. -/
theorem normalized_transport (g : FivePose) (p : Placement) (world : ℂ ≃ᵢ ℂ)
    (hp : placedVertices p = world '' jointVertices g.1) :
    normArea5 p (g.2.trans world) = area5 g := by
  unfold normArea5 area5 body5
  rw [hp, show (g.2.trans world) '' {z | z ∈ wormVertices} =
      world '' (g.2 '' {z | z ∈ wormVertices}) by rw [Set.image_image]; rfl,
    ← Set.image_union, convexHull_image_isometry, volume_image_isometry]


private theorem placement_of_oriented_crown (g : Fin 3 → (ℂ ≃ᵢ ℂ))
    (hc : ∃ a b : ℂ, ‖a‖ = 1 ∧ g 2 '' vertexSet 2 = (fun z => a * z + b) '' vertexSet 2) :
    ∃ p : Placement, placedVertices p = anchoredVertices g := by
  have hex : ∀ i : Fin 3, ∃ a b : ℂ, ‖a‖ = 1 ∧
      g i '' vertexSet i = (fun z => a * z + b) '' vertexSet i := by
    intro i
    fin_cases i
    · apply isometry_image_of_conj_symmetry (g 0) (vertexSet 0) (Real.pi / 3)
      exact conj_image_vertsT
    · apply isometry_image_of_conj_symmetry (g 1) (vertexSet 1) (Real.pi / 12)
      exact conj_image_vertsU
    · exact hc
  choose a b ha he using hex
  let p : Placement := ⟨fun i => (a i).arg, b⟩
  refine ⟨p, ?_⟩
  unfold placedVertices anchoredVertices
  congr 1
  apply iUnion_congr
  intro i
  rw [he i]
  congr 1
  funext z
  simp only [placeVertex, p, exp_arg_mul_I (ha i)]


theorem remove_mirrors (g : Fin 3 → (ℂ ≃ᵢ ℂ)) :
    ∃ (p : Placement) (world : ℂ ≃ᵢ ℂ), placedVertices p = world '' anchoredVertices g := by
  obtain ⟨a, b, ha, hC | hC⟩ := isometry_complex_classification (g 2)
  · obtain ⟨p, hp⟩ := placement_of_oriented_crown g
      ⟨a, b, ha, congrArg (fun f : ℂ → ℂ => f '' vertexSet 2) (funext hC)⟩
    exact ⟨p,IsometryEquiv.refl ℂ, by change _ = id '' _; rw [Set.image_id]; exact hp⟩
  · let g' : Fin 3 → (ℂ ≃ᵢ ℂ) := fun i => (g i).trans conjIsom
    have hc : ∃ a' b' : ℂ, ‖a'‖ = 1 ∧
        g' 2 '' vertexSet 2 = (fun z => a' * z + b') '' vertexSet 2 := by
      refine ⟨(starRingEnd ℂ) a, (starRingEnd ℂ) b, by simpa using ha, ?_⟩
      congr 1
      funext z
      change conjIsom ((g 2) z) = _
      rw [conjIsom_coe, hC z, map_add, map_mul]
      simp
    obtain ⟨p, hp⟩ := placement_of_oriented_crown g' hc
    exact ⟨p,conjIsom,hp.trans (anchoredVertices_conj g)⟩

theorem reduce_angles (p : Placement) : ∃ (q : Placement) (world : ℂ ≃ᵢ ℂ),
    AnglesNormalized q ∧ placedVertices q = world '' placedVertices p := by
  obtain ⟨r, hr, _, he⟩ := exists_period_reduced_placement p
  by_cases ht : r.angle 0 ≤ Real.pi / 3
  · refine ⟨r,IsometryEquiv.refl ℂ, ⟨⟨(hr 0).1, ht⟩, ?_, ?_⟩, by change _ = id '' _; rw [Set.image_id]; exact he⟩
    · exact hr 1
    · exact hr 2
  · obtain ⟨u, hu, heu⟩ := rotationSet_angle_representative
      (anglePeriod_pos 1) (vertex_rotation_periodic 1) (r.angle 1 + Real.pi)
    obtain ⟨c, hc, hec⟩ := rotationSet_angle_representative
      (anglePeriod_pos 2) (vertex_rotation_periodic 2) (r.angle 2 + Real.pi)
    let q : Placement := ⟨![r.angle 0 - Real.pi / 3, u, c], fun i => -r.translation i⟩
    have hT : rotationSet (r.angle 0 - Real.pi / 3) (vertexSet 0) =
        rotationSet (r.angle 0 + Real.pi) (vertexSet 0) := by
      have hper := (vertex_rotation_periodic 0).nsmul 2 (r.angle 0 - Real.pi / 3)
      have hx : r.angle 0 - Real.pi / 3 + (2 : ℕ) • anglePeriod 0 =
          r.angle 0 + Real.pi := by simp [anglePeriod]; ring
      rw [hx] at hper
      exact hper.symm
    have hset : placedVertices q = placedVertices (halfTurnPlacement r) := by
      apply placedVertices_eq_of_rotations (p := q) (q := halfTurnPlacement r) (fun _ => rfl)
      intro i
      fin_cases i
      · exact hT
      · exact heu.symm
      · exact hec.symm
    refine ⟨q,IsometryEquiv.neg ℂ, ⟨?_, hu, hc⟩, ?_⟩
    · have hr0 : 0 ≤ r.angle 0 ∧ r.angle 0 ≤ 2 * Real.pi / 3 := hr 0
      change 0 ≤ r.angle 0 - Real.pi / 3 ∧ r.angle 0 - Real.pi / 3 ≤ Real.pi / 3
      constructor <;> linarith
    · rw [hset, placedVertices_halfTurn, he]

theorem normalize_five (g : FivePose) : ∃ (q : Placement) (w : ℂ ≃ᵢ ℂ),
    AnglesNormalized q ∧ normArea5 q w = area5 g := by
  obtain ⟨p,m,hp⟩ := remove_mirrors (anchorJoint g.1)
  obtain ⟨q,n,hq,hs⟩ := reduce_angles p
  let world := (((g.1 0).symm.trans m).trans n)
  refine ⟨q,g.2.trans world,hq,normalized_transport g q world ?_⟩
  rw [hs,hp,anchor_joint_vertices,Set.image_image,Set.image_image]
  rfl

#print axioms normalize_five
end FifthStrict
