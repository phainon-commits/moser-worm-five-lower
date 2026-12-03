import GridRigid
import ActualHulls
import InnerHull
import AngularSound
import Dec03.IntegerCapBudget

open Complex Set MoserWorm FifthStrict FifthStrict.CircleChart FifthStrict.Inner
namespace Cloud.Joint.Rotation

structure Cell where
  hand : Fin 2
  quarter : Fin 4
  index : Nat
  denominator : Nat

def pad (i : Fin 13) : Fin 10 := if hk : i.val < 10 then ⟨i.val,hk⟩ else 0

def coords (c : Cell) (i : Fin 13) : ℚ × ℚ :=
  let p := FifthGridMap.coord c.hand c.quarter (pad i)
  ((p.1:ℚ)/10000000,(p.2:ℚ)/10000000)

def bern (c : Cell) (a b d : ℚ) : Prop :=
  let i : ℚ := c.index
  let z : ℚ := c.denominator
  let l := a*z^2 + b*i*z + d*i^2
  0 < l ∧ 0 < 2*l+b*z+2*d*i ∧ 0 < a*z^2+b*(i+1)*z+d*(i+1)^2
instance (c a b d) : Decidable (bern c a b d) := by unfold bern; infer_instance

def coordCheck (c : Cell) (a b lo hi : ℚ) : Prop :=
  bern c (a-lo) (2*b) (-a-lo) ∧ bern c (hi-a) (-2*b) (hi+a)
instance (c a b lo hi) : Decidable (coordCheck c a b lo hi) := by unfold coordCheck; infer_instance

def rectCheck (c : Cell) (r : Fin 13 → Rect) : Prop :=
  0 < c.denominator ∧ c.index < c.denominator ∧ ∀ j,
   coordCheck c (coords c j).1 (-(coords c j).2) (r j).lx (r j).ux ∧
   coordCheck c (coords c j).2 (coords c j).1 (r j).ly (r j).uy
instance (c r) : Decidable (rectCheck c r) := by unfold rectCheck; infer_instance

def rationalGrid (p : ℤ × ℤ) : PQ := ((p.1:ℚ)/10000000,(p.2:ℚ)/10000000)

def vertexCheck (r : Fin 13 → Rect) (p : ℤ × ℤ) (cert : Bool → Bool → Triple) : Prop :=
  ∀ a b, triCheck (fun i => cornerQ (r i) a b) (rationalGrid p) (cert a b)
instance (r p cert) : Decidable (vertexCheck r p cert) := by unfold vertexCheck; infer_instance

theorem bern_sound {c a b d} (h : bern c a b d) (zpos : 0 < c.denominator) (t : ℝ)
    (tl : (c.index:ℝ) ≤ c.denominator*t) (tu : (c.denominator:ℝ)*t ≤ c.index+1) :
    0 < (a:ℝ)+(b:ℝ)*t+(d:ℝ)*t^2 := by
  obtain ⟨l,m,r⟩ := h
  apply FifthAngular.interval_poly_pos _ _ _ _ _ _ (by exact_mod_cast zpos) tl tu
  · exact_mod_cast l
  · exact_mod_cast m
  · exact_mod_cast r

theorem coord_sound {c a b lo hi} (h : coordCheck c a b lo hi)
    (zpos : 0 < c.denominator) (t : ℝ)
    (tl : (c.index:ℝ) ≤ c.denominator*t) (tu : (c.denominator:ℝ)*t ≤ c.index+1) :
    (lo:ℝ) ≤ ((1-t^2)*(a:ℝ)+2*t*(b:ℝ))/(1+t^2) ∧
     ((1-t^2)*(a:ℝ)+2*t*(b:ℝ))/(1+t^2) ≤ (hi:ℝ) := by
  have dpos : 0 < 1+t^2 := by positivity
  obtain ⟨h1,h2⟩ := h
  have l := bern_sound h1 zpos t tl tu
  have r := bern_sound h2 zpos t tl tu
  push_cast at l r
  constructor
  · apply (le_div_iff₀ dpos).2
    nlinarith only [l]
  · apply (div_le_iff₀ dpos).2
    nlinarith only [r]

noncomputable def rotated (c : Cell) (t : ℝ) (j : Fin 13) : ℂ :=
  unitParam t * (FifthGridSupport.chartComplex c.hand c.quarter (pad j) / 10000000)

theorem rect_sound {c r} (h : rectCheck c r) (t : ℝ)
    (tl : (c.index:ℝ) ≤ c.denominator*t) (tu : (c.denominator:ℝ)*t ≤ c.index+1) (j : Fin 13) :
    insideRect (r j) (rotated c t j) := by
  obtain ⟨zp,_,hx⟩ := h
  obtain ⟨rx,ry⟩ := hx j
  have lr := coord_sound rx zp t tl tu
  have li := coord_sound ry zp t tl tu
  have rd : 1+t^2 ≠ 0 := by positivity
  let u := FifthGridMap.coord c.hand c.quarter (pad j)
  change insideRect (r j) (unitParam t * (⟨(u.1:ℝ),(u.2:ℝ)⟩ / 10000000))
  have hr : (unitParam t * ((⟨(u.1:ℝ),(u.2:ℝ)⟩:ℂ) / 10000000)).re =
     ((1-t^2)*((u.1:ℝ)/10000000)+2*t*(-((u.2:ℝ)/10000000)))/(1+t^2) := by
    simp only [unitParam,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
    field_simp
    ring
  have hi : (unitParam t * ((⟨(u.1:ℝ),(u.2:ℝ)⟩:ℂ) / 10000000)).im =
     ((1-t^2)*((u.2:ℝ)/10000000)+2*t*((u.1:ℝ)/10000000))/(1+t^2) := by
    simp only [unitParam,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    field_simp
  unfold insideRect
  rw [hr,hi]
  exact ⟨by simpa [coords,u] using lr, by simpa [coords,u] using li⟩

noncomputable def shift (c : Cell) (t : ℝ) (b : ℂ) : ℂ :=
  unitParam t * (turn c.quarter * flip (c.hand.val=1)
      (FifthStrict.toPlane FifthGridWitness.center)) + b

theorem vertex_inside (p : Placement) (g : ℂ ≃ᵢ ℂ) (c : Cell) (t : ℝ) (b : ℂ)
    (rigid : ∀ x, g x = unitParam t * (turn c.quarter * flip (c.hand.val=1) x) + b)
    (tl : (c.index:ℝ) ≤ c.denominator*t) (tu : (c.denominator:ℝ)*t ≤ c.index+1)
    {r : Fin 13 → Rect} (rectOK : rectCheck c r)
    (v : ℤ × ℤ) (cert : Bool → Bool → Triple) (accepted : vertexCheck r v cert) :
    FifthStrict.IntegerCaps.planeG v + shift c t b ∈ normHull5 p g := by
  let map : ℂ →ᵃ[ℝ] ℂ := AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ (shift c t b)
  let K := map ⁻¹' normHull5 p g
  have convexK : Convex ℝ K := (normHull5_convex p g).affine_preimage map
  have compact : IsCompact (normHull5 p g) :=
    ((placedVertices_finite p).union ((List.finite_toSet wormVertices).image g)).isCompact_convexHull ℝ
  have closedK : IsClosed K := compact.isClosed.preimage (continuous_id.add continuous_const)
  have placed j : rotated c t j ∈ K := by
    change rotated c t j + shift c t b ∈ normHull5 p g
    rw [rotated,shift,← FifthGridSupport.placed_point_chart]
    rw [← rigid]
    exact FifthGridRigid.in_convex_container g _ (normHull5_convex p g)
      (fun x hx => worm_subset5 p g ⟨x,hx,rfl⟩) (pad j)
  have inc := inner_of_corners r (rationalGrid v) cert accepted convexK closedK
    (rotated c t) placed (rect_sound rectOK t tl tu)
  change plane (rationalGrid v) + shift c t b ∈ normHull5 p g at inc
  have equ : plane (rationalGrid v) = FifthStrict.IntegerCaps.planeG v := by
    apply Complex.ext <;> simp [plane,rationalGrid,FifthStrict.IntegerCaps.planeG]
  rwa [equ] at inc

theorem polygon_inside (p : Placement) (g : ℂ ≃ᵢ ℂ) (c : Cell) (t : ℝ) (b : ℂ)
    (rigid : ∀ x, g x = unitParam t * (turn c.quarter * flip (c.hand.val=1) x) + b)
    (tl : (c.index:ℝ) ≤ c.denominator*t) (tu : (c.denominator:ℝ)*t ≤ c.index+1)
    {r : Fin 13 → Rect} (rectOK : rectCheck c r) {n : Nat}
    (q : Fin n → ℤ × ℤ) (cert : Fin n → Bool → Bool → Triple)
    (accepted : ∀ j, vertexCheck r (q j) (cert j)) :
    convexHull ℝ (range (fun j => FifthStrict.IntegerCaps.planeG (q j) + shift c t b))
      ⊆ normHull5 p g := by
  apply convexHull_min _ (normHull5_convex p g)
  rintro _ ⟨j,rfl⟩
  exact vertex_inside p g c t b rigid tl tu rectOK (q j) (cert j) (accepted j)

#print axioms polygon_inside
end Cloud.Joint.Rotation
