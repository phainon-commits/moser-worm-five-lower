import Cloud.Route.Crop.AppliedLinksPart0768Block0234
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0234
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30579,12,0),P768L30579S12O0.box),((768,30579,14,0),P768L30579S14O0.box),((768,30579,15,0),P768L30579S15O0.box),((768,30579,16,0),P768L30579S16O0.box),((768,30579,22,0),P768L30579S22O0.box),((768,30579,24,0),P768L30579S24O0.box),((768,30579,30,0),P768L30579S30O0.box),((768,30579,31,0),P768L30579S31O0.box),((768,30583,38,0),P768L30583S38O0.box),((768,30583,42,0),P768L30583S42O0.box),((768,30586,0,0),P768L30586S0O0.box),((768,30586,10,0),P768L30586S10O0.box),((768,30595,0,0),P768L30595S0O0.box),((768,30595,1,0),P768L30595S1O0.box),((768,30595,2,0),P768L30595S2O0.box),((768,30595,3,0),P768L30595S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30579S12O0 : source (768,30579,12,0) = some P768L30579S12O0.box := by decide +kernel
theorem sourceP768L30579S14O0 : source (768,30579,14,0) = some P768L30579S14O0.box := by decide +kernel
theorem sourceP768L30579S15O0 : source (768,30579,15,0) = some P768L30579S15O0.box := by decide +kernel
theorem sourceP768L30579S16O0 : source (768,30579,16,0) = some P768L30579S16O0.box := by decide +kernel
theorem sourceP768L30579S22O0 : source (768,30579,22,0) = some P768L30579S22O0.box := by decide +kernel
theorem sourceP768L30579S24O0 : source (768,30579,24,0) = some P768L30579S24O0.box := by decide +kernel
theorem sourceP768L30579S30O0 : source (768,30579,30,0) = some P768L30579S30O0.box := by decide +kernel
theorem sourceP768L30579S31O0 : source (768,30579,31,0) = some P768L30579S31O0.box := by decide +kernel
theorem sourceP768L30583S38O0 : source (768,30583,38,0) = some P768L30583S38O0.box := by decide +kernel
theorem sourceP768L30583S42O0 : source (768,30583,42,0) = some P768L30583S42O0.box := by decide +kernel
theorem sourceP768L30586S0O0 : source (768,30586,0,0) = some P768L30586S0O0.box := by decide +kernel
theorem sourceP768L30586S10O0 : source (768,30586,10,0) = some P768L30586S10O0.box := by decide +kernel
theorem sourceP768L30595S0O0 : source (768,30595,0,0) = some P768L30595S0O0.box := by decide +kernel
theorem sourceP768L30595S1O0 : source (768,30595,1,0) = some P768L30595S1O0.box := by decide +kernel
theorem sourceP768L30595S2O0 : source (768,30595,2,0) = some P768L30595S2O0.box := by decide +kernel
theorem sourceP768L30595S3O0 : source (768,30595,3,0) = some P768L30595S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30579,12,0) ∨ k = (768,30579,14,0) ∨ k = (768,30579,15,0) ∨ k = (768,30579,16,0) ∨ k = (768,30579,22,0) ∨ k = (768,30579,24,0) ∨ k = (768,30579,30,0) ∨ k = (768,30579,31,0) ∨ k = (768,30583,38,0) ∨ k = (768,30583,42,0) ∨ k = (768,30586,0,0) ∨ k = (768,30586,10,0) ∨ k = (768,30595,0,0) ∨ k = (768,30595,1,0) ∨ k = (768,30595,2,0) ∨ k = (768,30595,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30579S12O0.box = b := Option.some.inj (sourceP768L30579S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S12O0 p w inside
  · subst k
    have same : P768L30579S14O0.box = b := Option.some.inj (sourceP768L30579S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S14O0 p w inside
  · subst k
    have same : P768L30579S15O0.box = b := Option.some.inj (sourceP768L30579S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S15O0 p w inside
  · subst k
    have same : P768L30579S16O0.box = b := Option.some.inj (sourceP768L30579S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S16O0 p w inside
  · subst k
    have same : P768L30579S22O0.box = b := Option.some.inj (sourceP768L30579S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S22O0 p w inside
  · subst k
    have same : P768L30579S24O0.box = b := Option.some.inj (sourceP768L30579S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S24O0 p w inside
  · subst k
    have same : P768L30579S30O0.box = b := Option.some.inj (sourceP768L30579S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S30O0 p w inside
  · subst k
    have same : P768L30579S31O0.box = b := Option.some.inj (sourceP768L30579S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30579S31O0 p w inside
  · subst k
    have same : P768L30583S38O0.box = b := Option.some.inj (sourceP768L30583S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30583S38O0 p w inside
  · subst k
    have same : P768L30583S42O0.box = b := Option.some.inj (sourceP768L30583S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30583S42O0 p w inside
  · subst k
    have same : P768L30586S0O0.box = b := Option.some.inj (sourceP768L30586S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30586S0O0 p w inside
  · subst k
    have same : P768L30586S10O0.box = b := Option.some.inj (sourceP768L30586S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30586S10O0 p w inside
  · subst k
    have same : P768L30595S0O0.box = b := Option.some.inj (sourceP768L30595S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30595S0O0 p w inside
  · subst k
    have same : P768L30595S1O0.box = b := Option.some.inj (sourceP768L30595S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30595S1O0 p w inside
  · subst k
    have same : P768L30595S2O0.box = b := Option.some.inj (sourceP768L30595S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30595S2O0 p w inside
  · subst k
    have same : P768L30595S3O0.box = b := Option.some.inj (sourceP768L30595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0234.rowP768L30595S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0234
