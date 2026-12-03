import Cloud.Route.Crop.AppliedLinksPart0595Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0595Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((595,94,3,0),P595L94S3O0.box),((595,137,0,0),P595L137S0O0.box),((595,152,2,0),P595L152S2O0.box),((595,152,3,0),P595L152S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP595L94S3O0 : source (595,94,3,0) = some P595L94S3O0.box := by decide +kernel
theorem sourceP595L137S0O0 : source (595,137,0,0) = some P595L137S0O0.box := by decide +kernel
theorem sourceP595L152S2O0 : source (595,152,2,0) = some P595L152S2O0.box := by decide +kernel
theorem sourceP595L152S3O0 : source (595,152,3,0) = some P595L152S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (595,94,3,0) ∨ k = (595,137,0,0) ∨ k = (595,152,2,0) ∨ k = (595,152,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0595.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P595L94S3O0.box = b := Option.some.inj (sourceP595L94S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0595Block0000.rowP595L94S3O0 p w inside
  · subst k
    have same : P595L137S0O0.box = b := Option.some.inj (sourceP595L137S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0595Block0000.rowP595L137S0O0 p w inside
  · subst k
    have same : P595L152S2O0.box = b := Option.some.inj (sourceP595L152S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0595Block0000.rowP595L152S2O0 p w inside
  · subst k
    have same : P595L152S3O0.box = b := Option.some.inj (sourceP595L152S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0595Block0000.rowP595L152S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0595Block0000
