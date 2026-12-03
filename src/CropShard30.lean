import Packed00141_01
import Route0030_0000_04
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropShard30
set_option maxRecDepth 131072
set_option maxHeartbeats 0
open FifthStrict.CropIntegerSnapshot.Block0030_000
abbrev b0 := FifthStrict.CropGenerated.P30L112S0O0.box
theorem source0 : source (30,112,0,0) = some b0 := by decide +kernel
theorem links0 : ∀ k b, FifthStrict.CropGenerated.P30L112S0O0.localLedger k = some b → target k = some b := by
  intro k b h
  unfold FifthStrict.CropGenerated.P30L112S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ => simp at h
theorem route0 (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b0) :
    U4 < normArea5 p w ∨ member (nativeCoord p) target := by
  rcases CropRoute.packet_sound FifthStrict.CropGenerated.P30L112S0O0.localLedger FifthStrict.CropGenerated.P30L112S0O0.packet b0 FifthStrict.CropGenerated.P30L112S0O0.topology FifthStrict.CropGenerated.P30L112S0O0.area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links0 k b h,mem⟩
abbrev b1 := FifthStrict.CropGenerated.P30L112S1O0.box
theorem source1 : source (30,112,1,0) = some b1 := by decide +kernel
theorem links1 : ∀ k b, FifthStrict.CropGenerated.P30L112S1O0.localLedger k = some b → target k = some b := by
  intro k b h
  unfold FifthStrict.CropGenerated.P30L112S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ => simp at h
theorem route1 (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b1) :
    U4 < normArea5 p w ∨ member (nativeCoord p) target := by
  rcases CropRoute.packet_sound FifthStrict.CropGenerated.P30L112S1O0.localLedger FifthStrict.CropGenerated.P30L112S1O0.packet b1 FifthStrict.CropGenerated.P30L112S1O0.topology FifthStrict.CropGenerated.P30L112S1O0.area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links1 k b h,mem⟩
abbrev b2 := FifthStrict.CropGenerated.P30L112S2O0.box
theorem source2 : source (30,112,2,0) = some b2 := by decide +kernel
theorem links2 : ∀ k b, FifthStrict.CropGenerated.P30L112S2O0.localLedger k = some b → target k = some b := by
  intro k b h
  unfold FifthStrict.CropGenerated.P30L112S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ => simp at h
theorem route2 (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b2) :
    U4 < normArea5 p w ∨ member (nativeCoord p) target := by
  rcases CropRoute.packet_sound FifthStrict.CropGenerated.P30L112S2O0.localLedger FifthStrict.CropGenerated.P30L112S2O0.packet b2 FifthStrict.CropGenerated.P30L112S2O0.topology FifthStrict.CropGenerated.P30L112S2O0.area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links2 k b h,mem⟩
abbrev b3 := FifthStrict.CropGenerated.P30L112S3O0.box
theorem source3 : source (30,112,3,0) = some b3 := by decide +kernel
theorem links3 : ∀ k b, FifthStrict.CropGenerated.P30L112S3O0.localLedger k = some b → target k = some b := by
  intro k b h
  unfold FifthStrict.CropGenerated.P30L112S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ => simp at h
theorem route3 (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b3) :
    U4 < normArea5 p w ∨ member (nativeCoord p) target := by
  rcases CropRoute.packet_sound FifthStrict.CropGenerated.P30L112S3O0.localLedger FifthStrict.CropGenerated.P30L112S3O0.packet b3 FifthStrict.CropGenerated.P30L112S3O0.topology FifthStrict.CropGenerated.P30L112S3O0.area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links3 k b h,mem⟩
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) :
    k = (30,112,0,0) ∨
    k = (30,112,1,0) ∨
    k = (30,112,2,0) ∨
    k = (30,112,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, sourceRows, List.findSome?] at h
  aesop

theorem shard (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) target := by
  obtain ⟨k,b,h,inside⟩ := hit
  rcases source_cases k b h with h0 | h1 | h2 | h3
  · subst k
    have same : b0 = b := Option.some.inj (source0.symm.trans h)
    subst b
    exact route0 p w inside
  · subst k
    have same : b1 = b := Option.some.inj (source1.symm.trans h)
    subst b
    exact route1 p w inside
  · subst k
    have same : b2 = b := Option.some.inj (source2.symm.trans h)
    subst b
    exact route2 p w inside
  · subst k
    have same : b3 = b := Option.some.inj (source3.symm.trans h)
    subst b
    exact route3 p w inside
#print axioms shard
end FifthStrict.CropShard30
