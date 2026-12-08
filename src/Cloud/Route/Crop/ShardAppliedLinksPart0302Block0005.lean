import Cloud.Route.Crop.AppliedLinksPart0302Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,893,1,0),P302L893S1O0.box),((302,894,0,0),P302L894S0O0.box),((302,902,2,0),P302L902S2O0.box),((302,939,0,0),P302L939S0O0.box),((302,981,0,0),P302L981S0O0.box),((302,981,1,0),P302L981S1O0.box),((302,1000,0,0),P302L1000S0O0.box),((302,1000,6,0),P302L1000S6O0.box),((302,1000,7,0),P302L1000S7O0.box),((302,1000,8,0),P302L1000S8O0.box),((302,1004,2,0),P302L1004S2O0.box),((302,1004,3,0),P302L1004S3O0.box),((302,1004,4,0),P302L1004S4O0.box),((302,1005,3,0),P302L1005S3O0.box),((302,1005,4,0),P302L1005S4O0.box),((302,1006,1,0),P302L1006S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L893S1O0 : source (302,893,1,0) = some P302L893S1O0.box := by decide +kernel
theorem sourceP302L894S0O0 : source (302,894,0,0) = some P302L894S0O0.box := by decide +kernel
theorem sourceP302L902S2O0 : source (302,902,2,0) = some P302L902S2O0.box := by decide +kernel
theorem sourceP302L939S0O0 : source (302,939,0,0) = some P302L939S0O0.box := by decide +kernel
theorem sourceP302L981S0O0 : source (302,981,0,0) = some P302L981S0O0.box := by decide +kernel
theorem sourceP302L981S1O0 : source (302,981,1,0) = some P302L981S1O0.box := by decide +kernel
theorem sourceP302L1000S0O0 : source (302,1000,0,0) = some P302L1000S0O0.box := by decide +kernel
theorem sourceP302L1000S6O0 : source (302,1000,6,0) = some P302L1000S6O0.box := by decide +kernel
theorem sourceP302L1000S7O0 : source (302,1000,7,0) = some P302L1000S7O0.box := by decide +kernel
theorem sourceP302L1000S8O0 : source (302,1000,8,0) = some P302L1000S8O0.box := by decide +kernel
theorem sourceP302L1004S2O0 : source (302,1004,2,0) = some P302L1004S2O0.box := by decide +kernel
theorem sourceP302L1004S3O0 : source (302,1004,3,0) = some P302L1004S3O0.box := by decide +kernel
theorem sourceP302L1004S4O0 : source (302,1004,4,0) = some P302L1004S4O0.box := by decide +kernel
theorem sourceP302L1005S3O0 : source (302,1005,3,0) = some P302L1005S3O0.box := by decide +kernel
theorem sourceP302L1005S4O0 : source (302,1005,4,0) = some P302L1005S4O0.box := by decide +kernel
theorem sourceP302L1006S1O0 : source (302,1006,1,0) = some P302L1006S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,893,1,0) ∨ k = (302,894,0,0) ∨ k = (302,902,2,0) ∨ k = (302,939,0,0) ∨ k = (302,981,0,0) ∨ k = (302,981,1,0) ∨ k = (302,1000,0,0) ∨ k = (302,1000,6,0) ∨ k = (302,1000,7,0) ∨ k = (302,1000,8,0) ∨ k = (302,1004,2,0) ∨ k = (302,1004,3,0) ∨ k = (302,1004,4,0) ∨ k = (302,1005,3,0) ∨ k = (302,1005,4,0) ∨ k = (302,1006,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L893S1O0.box = b := Option.some.inj (sourceP302L893S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L893S1O0 p w inside
  · subst k
    have same : P302L894S0O0.box = b := Option.some.inj (sourceP302L894S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L894S0O0 p w inside
  · subst k
    have same : P302L902S2O0.box = b := Option.some.inj (sourceP302L902S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L902S2O0 p w inside
  · subst k
    have same : P302L939S0O0.box = b := Option.some.inj (sourceP302L939S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L939S0O0 p w inside
  · subst k
    have same : P302L981S0O0.box = b := Option.some.inj (sourceP302L981S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L981S0O0 p w inside
  · subst k
    have same : P302L981S1O0.box = b := Option.some.inj (sourceP302L981S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L981S1O0 p w inside
  · subst k
    have same : P302L1000S0O0.box = b := Option.some.inj (sourceP302L1000S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1000S0O0 p w inside
  · subst k
    have same : P302L1000S6O0.box = b := Option.some.inj (sourceP302L1000S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1000S6O0 p w inside
  · subst k
    have same : P302L1000S7O0.box = b := Option.some.inj (sourceP302L1000S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1000S7O0 p w inside
  · subst k
    have same : P302L1000S8O0.box = b := Option.some.inj (sourceP302L1000S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1000S8O0 p w inside
  · subst k
    have same : P302L1004S2O0.box = b := Option.some.inj (sourceP302L1004S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1004S2O0 p w inside
  · subst k
    have same : P302L1004S3O0.box = b := Option.some.inj (sourceP302L1004S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1004S3O0 p w inside
  · subst k
    have same : P302L1004S4O0.box = b := Option.some.inj (sourceP302L1004S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1004S4O0 p w inside
  · subst k
    have same : P302L1005S3O0.box = b := Option.some.inj (sourceP302L1005S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1005S3O0 p w inside
  · subst k
    have same : P302L1005S4O0.box = b := Option.some.inj (sourceP302L1005S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1005S4O0 p w inside
  · subst k
    have same : P302L1006S1O0.box = b := Option.some.inj (sourceP302L1006S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0005.rowP302L1006S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0005
