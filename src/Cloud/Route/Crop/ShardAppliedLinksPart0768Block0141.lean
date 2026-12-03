import Cloud.Route.Crop.AppliedLinksPart0768Block0141
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0141
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27624,6,0),P768L27624S6O0.box),((768,27626,0,0),P768L27626S0O0.box),((768,27629,0,0),P768L27629S0O0.box),((768,27629,1,0),P768L27629S1O0.box),((768,27630,3,0),P768L27630S3O0.box),((768,27631,1,0),P768L27631S1O0.box),((768,27631,3,0),P768L27631S3O0.box),((768,27631,4,0),P768L27631S4O0.box),((768,27631,5,0),P768L27631S5O0.box),((768,27631,6,0),P768L27631S6O0.box),((768,27634,0,0),P768L27634S0O0.box),((768,27634,1,0),P768L27634S1O0.box),((768,27638,0,0),P768L27638S0O0.box),((768,27638,1,0),P768L27638S1O0.box),((768,27638,4,0),P768L27638S4O0.box),((768,27647,2,0),P768L27647S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27624S6O0 : source (768,27624,6,0) = some P768L27624S6O0.box := by decide +kernel
theorem sourceP768L27626S0O0 : source (768,27626,0,0) = some P768L27626S0O0.box := by decide +kernel
theorem sourceP768L27629S0O0 : source (768,27629,0,0) = some P768L27629S0O0.box := by decide +kernel
theorem sourceP768L27629S1O0 : source (768,27629,1,0) = some P768L27629S1O0.box := by decide +kernel
theorem sourceP768L27630S3O0 : source (768,27630,3,0) = some P768L27630S3O0.box := by decide +kernel
theorem sourceP768L27631S1O0 : source (768,27631,1,0) = some P768L27631S1O0.box := by decide +kernel
theorem sourceP768L27631S3O0 : source (768,27631,3,0) = some P768L27631S3O0.box := by decide +kernel
theorem sourceP768L27631S4O0 : source (768,27631,4,0) = some P768L27631S4O0.box := by decide +kernel
theorem sourceP768L27631S5O0 : source (768,27631,5,0) = some P768L27631S5O0.box := by decide +kernel
theorem sourceP768L27631S6O0 : source (768,27631,6,0) = some P768L27631S6O0.box := by decide +kernel
theorem sourceP768L27634S0O0 : source (768,27634,0,0) = some P768L27634S0O0.box := by decide +kernel
theorem sourceP768L27634S1O0 : source (768,27634,1,0) = some P768L27634S1O0.box := by decide +kernel
theorem sourceP768L27638S0O0 : source (768,27638,0,0) = some P768L27638S0O0.box := by decide +kernel
theorem sourceP768L27638S1O0 : source (768,27638,1,0) = some P768L27638S1O0.box := by decide +kernel
theorem sourceP768L27638S4O0 : source (768,27638,4,0) = some P768L27638S4O0.box := by decide +kernel
theorem sourceP768L27647S2O0 : source (768,27647,2,0) = some P768L27647S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27624,6,0) ∨ k = (768,27626,0,0) ∨ k = (768,27629,0,0) ∨ k = (768,27629,1,0) ∨ k = (768,27630,3,0) ∨ k = (768,27631,1,0) ∨ k = (768,27631,3,0) ∨ k = (768,27631,4,0) ∨ k = (768,27631,5,0) ∨ k = (768,27631,6,0) ∨ k = (768,27634,0,0) ∨ k = (768,27634,1,0) ∨ k = (768,27638,0,0) ∨ k = (768,27638,1,0) ∨ k = (768,27638,4,0) ∨ k = (768,27647,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27624S6O0.box = b := Option.some.inj (sourceP768L27624S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27624S6O0 p w inside
  · subst k
    have same : P768L27626S0O0.box = b := Option.some.inj (sourceP768L27626S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27626S0O0 p w inside
  · subst k
    have same : P768L27629S0O0.box = b := Option.some.inj (sourceP768L27629S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27629S0O0 p w inside
  · subst k
    have same : P768L27629S1O0.box = b := Option.some.inj (sourceP768L27629S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27629S1O0 p w inside
  · subst k
    have same : P768L27630S3O0.box = b := Option.some.inj (sourceP768L27630S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27630S3O0 p w inside
  · subst k
    have same : P768L27631S1O0.box = b := Option.some.inj (sourceP768L27631S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27631S1O0 p w inside
  · subst k
    have same : P768L27631S3O0.box = b := Option.some.inj (sourceP768L27631S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27631S3O0 p w inside
  · subst k
    have same : P768L27631S4O0.box = b := Option.some.inj (sourceP768L27631S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27631S4O0 p w inside
  · subst k
    have same : P768L27631S5O0.box = b := Option.some.inj (sourceP768L27631S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27631S5O0 p w inside
  · subst k
    have same : P768L27631S6O0.box = b := Option.some.inj (sourceP768L27631S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27631S6O0 p w inside
  · subst k
    have same : P768L27634S0O0.box = b := Option.some.inj (sourceP768L27634S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27634S0O0 p w inside
  · subst k
    have same : P768L27634S1O0.box = b := Option.some.inj (sourceP768L27634S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27634S1O0 p w inside
  · subst k
    have same : P768L27638S0O0.box = b := Option.some.inj (sourceP768L27638S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27638S0O0 p w inside
  · subst k
    have same : P768L27638S1O0.box = b := Option.some.inj (sourceP768L27638S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27638S1O0 p w inside
  · subst k
    have same : P768L27638S4O0.box = b := Option.some.inj (sourceP768L27638S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27638S4O0 p w inside
  · subst k
    have same : P768L27647S2O0.box = b := Option.some.inj (sourceP768L27647S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0141.rowP768L27647S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0141
