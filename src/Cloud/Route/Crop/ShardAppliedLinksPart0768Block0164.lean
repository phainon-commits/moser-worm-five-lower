import Cloud.Route.Crop.AppliedLinksPart0768Block0164
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0164
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28254,5,0),P768L28254S5O0.box),((768,28254,7,0),P768L28254S7O0.box),((768,28254,12,0),P768L28254S12O0.box),((768,28254,13,0),P768L28254S13O0.box),((768,28256,1,0),P768L28256S1O0.box),((768,28256,13,0),P768L28256S13O0.box),((768,28256,14,0),P768L28256S14O0.box),((768,28258,4,0),P768L28258S4O0.box),((768,28260,3,0),P768L28260S3O0.box),((768,28260,7,0),P768L28260S7O0.box),((768,28263,8,0),P768L28263S8O0.box),((768,28267,4,0),P768L28267S4O0.box),((768,28267,8,0),P768L28267S8O0.box),((768,28267,14,0),P768L28267S14O0.box),((768,28267,15,0),P768L28267S15O0.box),((768,28269,8,0),P768L28269S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28254S5O0 : source (768,28254,5,0) = some P768L28254S5O0.box := by decide +kernel
theorem sourceP768L28254S7O0 : source (768,28254,7,0) = some P768L28254S7O0.box := by decide +kernel
theorem sourceP768L28254S12O0 : source (768,28254,12,0) = some P768L28254S12O0.box := by decide +kernel
theorem sourceP768L28254S13O0 : source (768,28254,13,0) = some P768L28254S13O0.box := by decide +kernel
theorem sourceP768L28256S1O0 : source (768,28256,1,0) = some P768L28256S1O0.box := by decide +kernel
theorem sourceP768L28256S13O0 : source (768,28256,13,0) = some P768L28256S13O0.box := by decide +kernel
theorem sourceP768L28256S14O0 : source (768,28256,14,0) = some P768L28256S14O0.box := by decide +kernel
theorem sourceP768L28258S4O0 : source (768,28258,4,0) = some P768L28258S4O0.box := by decide +kernel
theorem sourceP768L28260S3O0 : source (768,28260,3,0) = some P768L28260S3O0.box := by decide +kernel
theorem sourceP768L28260S7O0 : source (768,28260,7,0) = some P768L28260S7O0.box := by decide +kernel
theorem sourceP768L28263S8O0 : source (768,28263,8,0) = some P768L28263S8O0.box := by decide +kernel
theorem sourceP768L28267S4O0 : source (768,28267,4,0) = some P768L28267S4O0.box := by decide +kernel
theorem sourceP768L28267S8O0 : source (768,28267,8,0) = some P768L28267S8O0.box := by decide +kernel
theorem sourceP768L28267S14O0 : source (768,28267,14,0) = some P768L28267S14O0.box := by decide +kernel
theorem sourceP768L28267S15O0 : source (768,28267,15,0) = some P768L28267S15O0.box := by decide +kernel
theorem sourceP768L28269S8O0 : source (768,28269,8,0) = some P768L28269S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28254,5,0) ∨ k = (768,28254,7,0) ∨ k = (768,28254,12,0) ∨ k = (768,28254,13,0) ∨ k = (768,28256,1,0) ∨ k = (768,28256,13,0) ∨ k = (768,28256,14,0) ∨ k = (768,28258,4,0) ∨ k = (768,28260,3,0) ∨ k = (768,28260,7,0) ∨ k = (768,28263,8,0) ∨ k = (768,28267,4,0) ∨ k = (768,28267,8,0) ∨ k = (768,28267,14,0) ∨ k = (768,28267,15,0) ∨ k = (768,28269,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28254S5O0.box = b := Option.some.inj (sourceP768L28254S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28254S5O0 p w inside
  · subst k
    have same : P768L28254S7O0.box = b := Option.some.inj (sourceP768L28254S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28254S7O0 p w inside
  · subst k
    have same : P768L28254S12O0.box = b := Option.some.inj (sourceP768L28254S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28254S12O0 p w inside
  · subst k
    have same : P768L28254S13O0.box = b := Option.some.inj (sourceP768L28254S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28254S13O0 p w inside
  · subst k
    have same : P768L28256S1O0.box = b := Option.some.inj (sourceP768L28256S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28256S1O0 p w inside
  · subst k
    have same : P768L28256S13O0.box = b := Option.some.inj (sourceP768L28256S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28256S13O0 p w inside
  · subst k
    have same : P768L28256S14O0.box = b := Option.some.inj (sourceP768L28256S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28256S14O0 p w inside
  · subst k
    have same : P768L28258S4O0.box = b := Option.some.inj (sourceP768L28258S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28258S4O0 p w inside
  · subst k
    have same : P768L28260S3O0.box = b := Option.some.inj (sourceP768L28260S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28260S3O0 p w inside
  · subst k
    have same : P768L28260S7O0.box = b := Option.some.inj (sourceP768L28260S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28260S7O0 p w inside
  · subst k
    have same : P768L28263S8O0.box = b := Option.some.inj (sourceP768L28263S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28263S8O0 p w inside
  · subst k
    have same : P768L28267S4O0.box = b := Option.some.inj (sourceP768L28267S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28267S4O0 p w inside
  · subst k
    have same : P768L28267S8O0.box = b := Option.some.inj (sourceP768L28267S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28267S8O0 p w inside
  · subst k
    have same : P768L28267S14O0.box = b := Option.some.inj (sourceP768L28267S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28267S14O0 p w inside
  · subst k
    have same : P768L28267S15O0.box = b := Option.some.inj (sourceP768L28267S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28267S15O0 p w inside
  · subst k
    have same : P768L28269S8O0.box = b := Option.some.inj (sourceP768L28269S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0164.rowP768L28269S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0164
