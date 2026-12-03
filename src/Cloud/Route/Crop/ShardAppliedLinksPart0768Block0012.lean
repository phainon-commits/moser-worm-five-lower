import Cloud.Route.Crop.AppliedLinksPart0768Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,10541,3,0),P768L10541S3O0.box),((768,10541,5,0),P768L10541S5O0.box),((768,10687,3,0),P768L10687S3O0.box),((768,10687,4,0),P768L10687S4O0.box),((768,10687,5,0),P768L10687S5O0.box),((768,10921,1,0),P768L10921S1O0.box),((768,10921,4,0),P768L10921S4O0.box),((768,10921,5,0),P768L10921S5O0.box),((768,10921,6,0),P768L10921S6O0.box),((768,10921,7,0),P768L10921S7O0.box),((768,10921,8,0),P768L10921S8O0.box),((768,11065,0,0),P768L11065S0O0.box),((768,11264,0,0),P768L11264S0O0.box),((768,11264,1,0),P768L11264S1O0.box),((768,11327,3,0),P768L11327S3O0.box),((768,11513,0,0),P768L11513S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L10541S3O0 : source (768,10541,3,0) = some P768L10541S3O0.box := by decide +kernel
theorem sourceP768L10541S5O0 : source (768,10541,5,0) = some P768L10541S5O0.box := by decide +kernel
theorem sourceP768L10687S3O0 : source (768,10687,3,0) = some P768L10687S3O0.box := by decide +kernel
theorem sourceP768L10687S4O0 : source (768,10687,4,0) = some P768L10687S4O0.box := by decide +kernel
theorem sourceP768L10687S5O0 : source (768,10687,5,0) = some P768L10687S5O0.box := by decide +kernel
theorem sourceP768L10921S1O0 : source (768,10921,1,0) = some P768L10921S1O0.box := by decide +kernel
theorem sourceP768L10921S4O0 : source (768,10921,4,0) = some P768L10921S4O0.box := by decide +kernel
theorem sourceP768L10921S5O0 : source (768,10921,5,0) = some P768L10921S5O0.box := by decide +kernel
theorem sourceP768L10921S6O0 : source (768,10921,6,0) = some P768L10921S6O0.box := by decide +kernel
theorem sourceP768L10921S7O0 : source (768,10921,7,0) = some P768L10921S7O0.box := by decide +kernel
theorem sourceP768L10921S8O0 : source (768,10921,8,0) = some P768L10921S8O0.box := by decide +kernel
theorem sourceP768L11065S0O0 : source (768,11065,0,0) = some P768L11065S0O0.box := by decide +kernel
theorem sourceP768L11264S0O0 : source (768,11264,0,0) = some P768L11264S0O0.box := by decide +kernel
theorem sourceP768L11264S1O0 : source (768,11264,1,0) = some P768L11264S1O0.box := by decide +kernel
theorem sourceP768L11327S3O0 : source (768,11327,3,0) = some P768L11327S3O0.box := by decide +kernel
theorem sourceP768L11513S0O0 : source (768,11513,0,0) = some P768L11513S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,10541,3,0) ∨ k = (768,10541,5,0) ∨ k = (768,10687,3,0) ∨ k = (768,10687,4,0) ∨ k = (768,10687,5,0) ∨ k = (768,10921,1,0) ∨ k = (768,10921,4,0) ∨ k = (768,10921,5,0) ∨ k = (768,10921,6,0) ∨ k = (768,10921,7,0) ∨ k = (768,10921,8,0) ∨ k = (768,11065,0,0) ∨ k = (768,11264,0,0) ∨ k = (768,11264,1,0) ∨ k = (768,11327,3,0) ∨ k = (768,11513,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L10541S3O0.box = b := Option.some.inj (sourceP768L10541S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10541S3O0 p w inside
  · subst k
    have same : P768L10541S5O0.box = b := Option.some.inj (sourceP768L10541S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10541S5O0 p w inside
  · subst k
    have same : P768L10687S3O0.box = b := Option.some.inj (sourceP768L10687S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10687S3O0 p w inside
  · subst k
    have same : P768L10687S4O0.box = b := Option.some.inj (sourceP768L10687S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10687S4O0 p w inside
  · subst k
    have same : P768L10687S5O0.box = b := Option.some.inj (sourceP768L10687S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10687S5O0 p w inside
  · subst k
    have same : P768L10921S1O0.box = b := Option.some.inj (sourceP768L10921S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S1O0 p w inside
  · subst k
    have same : P768L10921S4O0.box = b := Option.some.inj (sourceP768L10921S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S4O0 p w inside
  · subst k
    have same : P768L10921S5O0.box = b := Option.some.inj (sourceP768L10921S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S5O0 p w inside
  · subst k
    have same : P768L10921S6O0.box = b := Option.some.inj (sourceP768L10921S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S6O0 p w inside
  · subst k
    have same : P768L10921S7O0.box = b := Option.some.inj (sourceP768L10921S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S7O0 p w inside
  · subst k
    have same : P768L10921S8O0.box = b := Option.some.inj (sourceP768L10921S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L10921S8O0 p w inside
  · subst k
    have same : P768L11065S0O0.box = b := Option.some.inj (sourceP768L11065S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L11065S0O0 p w inside
  · subst k
    have same : P768L11264S0O0.box = b := Option.some.inj (sourceP768L11264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L11264S0O0 p w inside
  · subst k
    have same : P768L11264S1O0.box = b := Option.some.inj (sourceP768L11264S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L11264S1O0 p w inside
  · subst k
    have same : P768L11327S3O0.box = b := Option.some.inj (sourceP768L11327S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L11327S3O0 p w inside
  · subst k
    have same : P768L11513S0O0.box = b := Option.some.inj (sourceP768L11513S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0012.rowP768L11513S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0012
