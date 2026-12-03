import UpperFan
open Real
namespace FifthStrict.Upper
def r3L : ℚ := (1732050807568877293527446341505872366942805253810380628055806979451933/1000000000000000000000000000000000000000000000000000000000000000000000)
def r3H : ℚ := (17320508075688772935274463415058723669428052538103806280558069794519331/10000000000000000000000000000000000000000000000000000000000000000000000)
def rZL : ℚ := (935147047260482986336237991579390215291167558133884341259702495142610407/10000000000000000000000000000000000000000000000000000000000000000000000)
def rZH : ℚ := (116893380907560373292029748947423776911395944766735542657462811892826301/1250000000000000000000000000000000000000000000000000000000000000000000)
def cpL : ℚ := (1207407282861335358437178999661121709542381048760505688002928845388029/1250000000000000000000000000000000000000000000000000000000000000000000)
def cpH : ℚ := (9659258262890682867497431997288973676339048390084045504023430763104233/10000000000000000000000000000000000000000000000000000000000000000000000)
def spL : ℚ := (2588190451025207623488988376240483283490689013199305138140032073150569/10000000000000000000000000000000000000000000000000000000000000000000000)
def spH : ℚ := (258819045102520762348898837624048328349068901319930513814003207315057/1000000000000000000000000000000000000000000000000000000000000000000000)
def caL : ℚ := (652630961100257957742031139477445050968703524058661259453084741675663/5000000000000000000000000000000000000000000000000000000000000000000000)
def caH : ℚ := (1305261922200515915484062278954890101937407048117322518906169483351329/10000000000000000000000000000000000000000000000000000000000000000000000)
def saL : ℚ := (495722430686905205572278763464281435638869137224051135729387301764461/500000000000000000000000000000000000000000000000000000000000000000000)
def saH : ℚ := (9914448613738104111445575269285628712777382744481022714587746035289221/10000000000000000000000000000000000000000000000000000000000000000000000)

private theorem sqrt_encl {l h : ℚ} {x : ℝ}
    (low : (l:ℝ)^2 ≤ x) (high : x ≤ (h:ℝ)^2) (pos : 0 ≤ h) :
    (l:ℝ) ≤ √x ∧ √x ≤ (h:ℝ) :=
  ⟨Real.le_sqrt_of_sq_le low, Real.sqrt_le_iff.mpr ⟨by exact_mod_cast pos, high⟩⟩

theorem r3_bound : (r3L : ℝ) ≤ √3 ∧ √3 ≤ (r3H : ℝ) := by
  apply sqrt_encl <;> norm_num [r3L,r3H]
theorem rZ_bound : (rZL : ℝ) ≤ √8745 ∧ √8745 ≤ (rZH : ℝ) := by
  apply sqrt_encl <;> norm_num [rZL,rZH]

theorem cp_bound : (cpL : ℝ) ≤ cos (π/12) ∧ cos (π/12) ≤ (cpH : ℝ) := by
  have hz := r3_bound
  rw [show π / 12 = (π / 6) / 2 by ring, Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [Real.cos_pi_div_six]
  apply sqrt_encl
  · have he : cpL^2 ≤ (1+(1/2)*r3L)/2 := by decide +kernel
    have h : (cpL:ℝ)^2 ≤ (1+(1/2)*(r3L:ℝ))/2 := by norm_num [cpL,cpH,r3L,r3H]
    linarith [hz.1,hz.2]
  · have he : (1+(1/2)*r3H)/2 ≤ cpH^2 := by decide +kernel
    have h : (1+(1/2)*(r3H:ℝ))/2 ≤ (cpH:ℝ)^2 := by norm_num [cpL,cpH,r3L,r3H]
    linarith [hz.1,hz.2]
  · decide +kernel

theorem sp_bound : (spL : ℝ) ≤ sin (π/12) ∧ sin (π/12) ≤ (spH : ℝ) := by
  have hz := r3_bound
  rw [show π / 12 = (π / 6) / 2 by ring, Real.sin_half_eq_sqrt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [Real.cos_pi_div_six]
  apply sqrt_encl
  · have he : spL^2 ≤ (1+(-1/2)*r3H)/2 := by decide +kernel
    have h : (spL:ℝ)^2 ≤ (1+(-1/2)*(r3H:ℝ))/2 := by norm_num [spL,spH,r3H,r3L]
    linarith [hz.1,hz.2]
  · have he : (1+(-1/2)*r3L)/2 ≤ spH^2 := by decide +kernel
    have h : (1+(-1/2)*(r3L:ℝ))/2 ≤ (spH:ℝ)^2 := by norm_num [spL,spH,r3H,r3L]
    linarith [hz.1,hz.2]
  · decide +kernel

theorem ca_bound : (caL : ℝ) ≤ cos (11*π/24) ∧ cos (11*π/24) ≤ (caH : ℝ) := by
  have hz := cp_bound
  rw [show 11 * π / 24 = (11 * π / 12) / 2 by ring, Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [show 11 * π / 12 = π - π / 12 by ring, Real.cos_pi_sub]
  apply sqrt_encl
  · have he : caL^2 ≤ (1+(-1)*cpH)/2 := by decide +kernel
    have h : (caL:ℝ)^2 ≤ (1+(-1)*(cpH:ℝ))/2 := by norm_num [caL,caH,cpH,cpL]
    linarith [hz.1,hz.2]
  · have he : (1+(-1)*cpL)/2 ≤ caH^2 := by decide +kernel
    have h : (1+(-1)*(cpL:ℝ))/2 ≤ (caH:ℝ)^2 := by norm_num [caL,caH,cpH,cpL]
    linarith [hz.1,hz.2]
  · decide +kernel

theorem sa_bound : (saL : ℝ) ≤ sin (11*π/24) ∧ sin (11*π/24) ≤ (saH : ℝ) := by
  have hz := cp_bound
  rw [show 11 * π / 24 = (11 * π / 12) / 2 by ring, Real.sin_half_eq_sqrt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [show 11 * π / 12 = π - π / 12 by ring, Real.cos_pi_sub]
  apply sqrt_encl
  · have he : saL^2 ≤ (1+(1)*cpL)/2 := by decide +kernel
    have h : (saL:ℝ)^2 ≤ (1+(1)*(cpL:ℝ))/2 := by norm_num [saL,saH,cpL,cpH]
    linarith [hz.1,hz.2]
  · have he : (1+(1)*cpH)/2 ≤ saH^2 := by decide +kernel
    have h : (1+(1)*(cpH:ℝ))/2 ≤ (saH:ℝ)^2 := by norm_num [saL,saH,cpL,cpH]
    linarith [hz.1,hz.2]
  · decide +kernel
theorem cos2_bound : -(cpH : ℝ) ≤ cos (11*π/12) ∧ cos (11*π/12) ≤ -(cpL : ℝ) := by
  rw [show 11*π/12 = π-π/12 by ring, Real.cos_pi_sub]
  exact ⟨neg_le_neg cp_bound.2, neg_le_neg cp_bound.1⟩
theorem sin2_bound : (spL : ℝ) ≤ sin (11*π/12) ∧ sin (11*π/12) ≤ (spH : ℝ) := by
  rw [show 11*π/12 = π-π/12 by ring, Real.sin_pi_sub]
  exact sp_bound

#print axioms ca_bound
#print axioms sa_bound
end FifthStrict.Upper
