import Cloud.Route.Crop.AppliedLinksPart0768Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,17281,10,0),P768L17281S10O0.box),((768,17281,11,0),P768L17281S11O0.box),((768,17304,5,0),P768L17304S5O0.box),((768,17314,2,0),P768L17314S2O0.box),((768,17314,3,0),P768L17314S3O0.box),((768,17316,1,0),P768L17316S1O0.box),((768,17629,4,0),P768L17629S4O0.box),((768,17629,5,0),P768L17629S5O0.box),((768,17953,0,0),P768L17953S0O0.box),((768,18013,4,0),P768L18013S4O0.box),((768,18015,0,0),P768L18015S0O0.box),((768,18015,4,0),P768L18015S4O0.box),((768,18015,7,0),P768L18015S7O0.box),((768,18015,9,0),P768L18015S9O0.box),((768,18107,1,0),P768L18107S1O0.box),((768,18131,1,0),P768L18131S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L17281S10O0 : source (768,17281,10,0) = some P768L17281S10O0.box := by decide +kernel
theorem sourceP768L17281S11O0 : source (768,17281,11,0) = some P768L17281S11O0.box := by decide +kernel
theorem sourceP768L17304S5O0 : source (768,17304,5,0) = some P768L17304S5O0.box := by decide +kernel
theorem sourceP768L17314S2O0 : source (768,17314,2,0) = some P768L17314S2O0.box := by decide +kernel
theorem sourceP768L17314S3O0 : source (768,17314,3,0) = some P768L17314S3O0.box := by decide +kernel
theorem sourceP768L17316S1O0 : source (768,17316,1,0) = some P768L17316S1O0.box := by decide +kernel
theorem sourceP768L17629S4O0 : source (768,17629,4,0) = some P768L17629S4O0.box := by decide +kernel
theorem sourceP768L17629S5O0 : source (768,17629,5,0) = some P768L17629S5O0.box := by decide +kernel
theorem sourceP768L17953S0O0 : source (768,17953,0,0) = some P768L17953S0O0.box := by decide +kernel
theorem sourceP768L18013S4O0 : source (768,18013,4,0) = some P768L18013S4O0.box := by decide +kernel
theorem sourceP768L18015S0O0 : source (768,18015,0,0) = some P768L18015S0O0.box := by decide +kernel
theorem sourceP768L18015S4O0 : source (768,18015,4,0) = some P768L18015S4O0.box := by decide +kernel
theorem sourceP768L18015S7O0 : source (768,18015,7,0) = some P768L18015S7O0.box := by decide +kernel
theorem sourceP768L18015S9O0 : source (768,18015,9,0) = some P768L18015S9O0.box := by decide +kernel
theorem sourceP768L18107S1O0 : source (768,18107,1,0) = some P768L18107S1O0.box := by decide +kernel
theorem sourceP768L18131S1O0 : source (768,18131,1,0) = some P768L18131S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,17281,10,0) ∨ k = (768,17281,11,0) ∨ k = (768,17304,5,0) ∨ k = (768,17314,2,0) ∨ k = (768,17314,3,0) ∨ k = (768,17316,1,0) ∨ k = (768,17629,4,0) ∨ k = (768,17629,5,0) ∨ k = (768,17953,0,0) ∨ k = (768,18013,4,0) ∨ k = (768,18015,0,0) ∨ k = (768,18015,4,0) ∨ k = (768,18015,7,0) ∨ k = (768,18015,9,0) ∨ k = (768,18107,1,0) ∨ k = (768,18131,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L17281S10O0.box = b := Option.some.inj (sourceP768L17281S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17281S10O0 p w inside
  · subst k
    have same : P768L17281S11O0.box = b := Option.some.inj (sourceP768L17281S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17281S11O0 p w inside
  · subst k
    have same : P768L17304S5O0.box = b := Option.some.inj (sourceP768L17304S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17304S5O0 p w inside
  · subst k
    have same : P768L17314S2O0.box = b := Option.some.inj (sourceP768L17314S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17314S2O0 p w inside
  · subst k
    have same : P768L17314S3O0.box = b := Option.some.inj (sourceP768L17314S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17314S3O0 p w inside
  · subst k
    have same : P768L17316S1O0.box = b := Option.some.inj (sourceP768L17316S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17316S1O0 p w inside
  · subst k
    have same : P768L17629S4O0.box = b := Option.some.inj (sourceP768L17629S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17629S4O0 p w inside
  · subst k
    have same : P768L17629S5O0.box = b := Option.some.inj (sourceP768L17629S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17629S5O0 p w inside
  · subst k
    have same : P768L17953S0O0.box = b := Option.some.inj (sourceP768L17953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L17953S0O0 p w inside
  · subst k
    have same : P768L18013S4O0.box = b := Option.some.inj (sourceP768L18013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18013S4O0 p w inside
  · subst k
    have same : P768L18015S0O0.box = b := Option.some.inj (sourceP768L18015S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18015S0O0 p w inside
  · subst k
    have same : P768L18015S4O0.box = b := Option.some.inj (sourceP768L18015S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18015S4O0 p w inside
  · subst k
    have same : P768L18015S7O0.box = b := Option.some.inj (sourceP768L18015S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18015S7O0 p w inside
  · subst k
    have same : P768L18015S9O0.box = b := Option.some.inj (sourceP768L18015S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18015S9O0 p w inside
  · subst k
    have same : P768L18107S1O0.box = b := Option.some.inj (sourceP768L18107S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18107S1O0 p w inside
  · subst k
    have same : P768L18131S1O0.box = b := Option.some.inj (sourceP768L18131S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0029.rowP768L18131S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0029
