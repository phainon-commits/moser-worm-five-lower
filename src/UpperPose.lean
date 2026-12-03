import Strictness

open MoserWorm Set MeasureTheory Complex
open scoped ENNReal

noncomputable section
namespace FifthStrict.Upper

-- The nine decimal strings are exact rationals from upper-four-result.json.
def upperH : Fin 3 → ℚ := ![(1696155164944007446245677393651716287595946077660037886819164693199378011145694669887/50000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1074679069243063323617065984075367200914786026369887721313987229161733376053870408151/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (649279665496439052140259099378372517108385905816877802488815169976934092294499147173/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def upperX : Fin 3 → ℚ := ![(4324573796790992398984866694640268984561699594796683443606481938094042347371906505743/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3973804611335411300529106006938229644055196579913039061003186363549448699760357212323/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1957447970459800182562974555945896464736648892061408117629309411857874912994236433103/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def upperY : Fin 3 → ℚ := ![(-2751129108873733759923374765873682918764200212433428133842819515136226189636276251737/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1323818955247396025941216738115281623372673259745785945397616483477527344354579434629/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-800374748527513037083033424672319090805017304054004122349143296169820778633727659823/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]

def rotC (h : ℝ) : ℝ := (1-h*h)/(1+h*h)
def rotS (h : ℝ) : ℝ := (2*h)/(1+h*h)
def rot (h : ℝ) : ℂ := ⟨rotC h, rotS h⟩

def upperTransform (h x y : ℝ) (u : ℂ) : ℂ :=
  rot h * u + ⟨x + 1/2,y⟩

theorem upperTransform_re (h x y : ℝ) (u : ℂ) :
    (upperTransform h x y u).re = rotC h * u.re - rotS h * u.im + (x + 1/2) :=
  rfl

theorem upperTransform_im (h x y : ℝ) (u : ℂ) :
    (upperTransform h x y u).im = rotS h * u.re + rotC h * u.im + y := by
  change rotC h * u.im + rotS h * u.re + y = _
  ring

def upperAt (i : Fin 3) (u : ℂ) : ℂ := upperTransform (upperH i) (upperX i) (upperY i) u

def upperCos : ℝ := Real.cos (11*Real.pi/24)
def upperSin : ℝ := Real.sin (11*Real.pi/24)
def upperCosDouble : ℝ := Real.cos (11*Real.pi/12)
def upperSinDouble : ℝ := Real.sin (11*Real.pi/12)

def upperPoint : Fin 13 → ℂ :=
  ![0,1,
    upperAt 0 0, upperAt 0 ⟨1/2,0⟩, upperAt 0 ⟨1/4,-Real.sqrt 3 / 4⟩,
    upperAt 1 0, upperAt 1 ⟨1/3,0⟩, upperAt 1 ⟨(1+upperCos)/3,upperSin/3⟩,
    upperAt 1 ⟨(1+upperCos+upperCosDouble)/3,(upperSin+upperSinDouble)/3⟩,
    upperAt 2 0, upperAt 2 ⟨7/128,Real.sqrt 8745/1024⟩,
    upperAt 2 ⟨105/128,-Real.sqrt 8745/1024⟩, upperAt 2 ⟨7/8,0⟩]

theorem norm_rot (h : ℝ) : ‖rot h‖ = 1 := by
  rw [Complex.norm_def]
  have hp : 1+h*h ≠ 0 := by nlinarith [sq_nonneg h]
  have hn : Complex.normSq (rot h) = 1 := by
    simp only [Complex.normSq_apply, rot, rotC, rotS]
    field_simp
    ring
  rw [hn, Real.sqrt_one]

def rotation (h : ℝ) : ℂ ≃ᵢ ℂ where
  toEquiv :=
    { toFun := fun z => rot h * z
      invFun := fun z => (rot h)⁻¹ * z
      left_inv := fun z => by
        have hn : rot h ≠ 0 := fun hz => by simpa [hz] using norm_rot h
        change (rot h)⁻¹ * (rot h * z) = z
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      right_inv := fun z => by
        have hn : rot h ≠ 0 := fun hz => by simpa [hz] using norm_rot h
        change rot h * ((rot h)⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul] }
  isometry_toFun := Isometry.of_dist_eq (fun x y => by
    change dist (rot h * x) (rot h * y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_rot, one_mul])

def upperMotion (i : Fin 3) : ℂ ≃ᵢ ℂ :=
  (rotation (upperH i)).trans (IsometryEquiv.addRight ⟨(upperX i : ℝ)+1/2,upperY i⟩)

theorem upperMotion_apply (i : Fin 3) (z : ℂ) : upperMotion i z = upperAt i z := rfl

def upperTShift : ℂ := ⟨1/4,-Real.sqrt 3/12⟩
def upperUShift : ℂ :=
  ⟨(3+2*upperCos+upperCosDouble)/12,(2*upperSin+upperSinDouble)/12⟩

def upperPose : FourPose :=
  ![IsometryEquiv.addRight (1/2 : ℂ),
    (Complex.conjLIE.toIsometryEquiv.trans (IsometryEquiv.addRight upperTShift)).trans (upperMotion 0),
    (IsometryEquiv.addRight upperUShift).trans (upperMotion 1),
    (IsometryEquiv.addRight (7/16 : ℂ)).trans (upperMotion 2)]

theorem upperPose_T (z : ℂ) :
    upperPose 1 z = upperAt 0 ((starRingEnd ℂ) z + upperTShift) := rfl

theorem upperPose_U (z : ℂ) : upperPose 2 z = upperAt 1 (z+upperUShift) := rfl

theorem upperPose_C (z : ℂ) : upperPose 3 z = upperAt 2 (z+7/16) := rfl

/-- The four exact motions send their centered template vertices to the paper-order points. -/
theorem upperPose_vertices_subset : jointVertices upperPose ⊆ range upperPoint := by
  intro q hq
  rcases hq with hl | hrs
  · obtain ⟨z,hz,rfl⟩ := hl
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨0, ?_⟩
      change (0 : ℂ) = -(1/2) + 1/2
      ring
    · refine ⟨1, ?_⟩
      change (1 : ℂ) = 1/2 + 1/2
      ring
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hrs
    obtain ⟨z,hz,rfl⟩ := hi
    fin_cases i
    · change z ∈ vertsT at hz
      change upperPose 1 z ∈ range upperPoint
      rw [upperPose_T]
      simp only [vertsT,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨2, ?_⟩
        change upperAt 0 0 = upperAt 0 ((starRingEnd ℂ) _ + upperTShift)
        congr 1
        apply Complex.ext <;> simp [upperTShift] <;> ring
      · refine ⟨3, ?_⟩
        change upperAt 0 ⟨1/2,0⟩ = upperAt 0 ((starRingEnd ℂ) _ + upperTShift)
        congr 1
        apply Complex.ext <;> simp [upperTShift] <;> ring
      · refine ⟨4, ?_⟩
        change upperAt 0 ⟨1/4,-Real.sqrt 3/4⟩ = upperAt 0 ((starRingEnd ℂ) _ + upperTShift)
        congr 1
        apply Complex.ext <;> simp [upperTShift] <;> ring
    · change z ∈ vertsU at hz
      change upperPose 2 z ∈ range upperPoint
      rw [upperPose_U]
      simp only [vertsU,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨5, ?_⟩
        change upperAt 1 0 = upperAt 1 (_ + upperUShift)
        congr 1
        apply Complex.ext <;> simp [upperUShift,upperCos,upperSin,upperCosDouble,upperSinDouble] <;> ring
      · refine ⟨6, ?_⟩
        change upperAt 1 ⟨1/3,0⟩ = upperAt 1 (_ + upperUShift)
        congr 1
        apply Complex.ext <;> simp [upperUShift,upperCos,upperSin,upperCosDouble,upperSinDouble] <;> ring
      · refine ⟨7, ?_⟩
        change upperAt 1 ⟨(1+upperCos)/3,upperSin/3⟩ = upperAt 1 (_ + upperUShift)
        congr 1
        apply Complex.ext <;> simp [upperUShift,upperCos,upperSin,upperCosDouble,upperSinDouble] <;> ring
      · refine ⟨8, ?_⟩
        change upperAt 1 ⟨(1+upperCos+upperCosDouble)/3,(upperSin+upperSinDouble)/3⟩ =
          upperAt 1 (_ + upperUShift)
        congr 1
        apply Complex.ext <;> simp [upperUShift,upperCos,upperSin,upperCosDouble,upperSinDouble] <;> ring
    · change z ∈ vertsC at hz
      change upperPose 3 z ∈ range upperPoint
      rw [upperPose_C]
      simp only [vertsC,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨9, ?_⟩
        change upperAt 2 0 = upperAt 2 (_+7/16)
        congr 1
        apply Complex.ext <;> norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im]
      · refine ⟨11, ?_⟩
        change upperAt 2 ⟨105/128,-Real.sqrt 8745/1024⟩ = upperAt 2 (_+7/16)
        congr 1
        apply Complex.ext <;> norm_num [crownY,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
      · refine ⟨12, ?_⟩
        change upperAt 2 ⟨7/8,0⟩ = upperAt 2 (_+7/16)
        congr 1
        apply Complex.ext <;> norm_num [Complex.div_ofNat_re,Complex.div_ofNat_im]
      · refine ⟨10, ?_⟩
        change upperAt 2 ⟨7/128,Real.sqrt 8745/1024⟩ = upperAt 2 (_+7/16)
        congr 1
        apply Complex.ext <;> norm_num [crownY,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

/-- A convex region containing the exact 13 points bounds the realized four-worm area. -/
theorem upperPose_area_le {K : Set ℂ} (hK : Convex ℝ K)
    (hpts : ∀ i, upperPoint i ∈ K) (hvol : volume K ≤ ENNReal.ofReal U4) :
    area4 upperPose ≤ U4 := by
  have hsets : jointVertices upperPose ⊆ K :=
    upperPose_vertices_subset.trans (by rintro _ ⟨i,rfl⟩; exact hpts i)
  have hm : volume (body4 upperPose) ≤ volume K :=
    measure_mono (convexHull_min hsets hK)
  have hn : 0 ≤ U4 := by norm_num [U4, U4Q]
  have htop : volume K ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hn] at hr
  exact (ENNReal.toReal_mono htop hm).trans hr

theorem mu4_le_of_upperPoints {K : Set ℂ} (hK : Convex ℝ K)
    (hpts : ∀ i, upperPoint i ∈ K) (hvol : volume K ≤ ENNReal.ofReal U4) : mu4 ≤ U4 :=
  (mu4_le upperPose).trans (upperPose_area_le hK hpts hvol)

theorem upperWitness_of_upperPoints {K : Set ℂ} (hK : Convex ℝ K)
    (hpts : ∀ i, upperPoint i ∈ K) (hvol : volume K ≤ ENNReal.ofReal U4) :
    ∃ g, area4 g ≤ U4 :=
  ⟨upperPose,upperPose_area_le hK hpts hvol⟩

end FifthStrict.Upper

#print axioms FifthStrict.Upper.upperPose

#print axioms FifthStrict.Upper.mu4_le_of_upperPoints
#print axioms FifthStrict.Upper.upperWitness_of_upperPoints


