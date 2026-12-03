import Cloud.Route.Crop.AppliedLinksPart0382Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,7165,0,0),P382L7165S0O0.box),((382,7554,0,0),P382L7554S0O0.box),((382,7584,1,0),P382L7584S1O0.box),((382,7584,2,0),P382L7584S2O0.box),((382,7733,2,0),P382L7733S2O0.box),((382,7951,0,0),P382L7951S0O0.box),((382,7951,1,0),P382L7951S1O0.box),((382,8000,0,0),P382L8000S0O0.box),((382,8010,0,0),P382L8010S0O0.box),((382,8015,3,0),P382L8015S3O0.box),((382,8058,0,0),P382L8058S0O0.box),((382,8064,0,0),P382L8064S0O0.box),((382,8064,1,0),P382L8064S1O0.box),((382,8064,3,0),P382L8064S3O0.box),((382,8064,6,0),P382L8064S6O0.box),((382,8064,7,0),P382L8064S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L7165S0O0 : source (382,7165,0,0) = some P382L7165S0O0.box := by decide +kernel
theorem sourceP382L7554S0O0 : source (382,7554,0,0) = some P382L7554S0O0.box := by decide +kernel
theorem sourceP382L7584S1O0 : source (382,7584,1,0) = some P382L7584S1O0.box := by decide +kernel
theorem sourceP382L7584S2O0 : source (382,7584,2,0) = some P382L7584S2O0.box := by decide +kernel
theorem sourceP382L7733S2O0 : source (382,7733,2,0) = some P382L7733S2O0.box := by decide +kernel
theorem sourceP382L7951S0O0 : source (382,7951,0,0) = some P382L7951S0O0.box := by decide +kernel
theorem sourceP382L7951S1O0 : source (382,7951,1,0) = some P382L7951S1O0.box := by decide +kernel
theorem sourceP382L8000S0O0 : source (382,8000,0,0) = some P382L8000S0O0.box := by decide +kernel
theorem sourceP382L8010S0O0 : source (382,8010,0,0) = some P382L8010S0O0.box := by decide +kernel
theorem sourceP382L8015S3O0 : source (382,8015,3,0) = some P382L8015S3O0.box := by decide +kernel
theorem sourceP382L8058S0O0 : source (382,8058,0,0) = some P382L8058S0O0.box := by decide +kernel
theorem sourceP382L8064S0O0 : source (382,8064,0,0) = some P382L8064S0O0.box := by decide +kernel
theorem sourceP382L8064S1O0 : source (382,8064,1,0) = some P382L8064S1O0.box := by decide +kernel
theorem sourceP382L8064S3O0 : source (382,8064,3,0) = some P382L8064S3O0.box := by decide +kernel
theorem sourceP382L8064S6O0 : source (382,8064,6,0) = some P382L8064S6O0.box := by decide +kernel
theorem sourceP382L8064S7O0 : source (382,8064,7,0) = some P382L8064S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,7165,0,0) ∨ k = (382,7554,0,0) ∨ k = (382,7584,1,0) ∨ k = (382,7584,2,0) ∨ k = (382,7733,2,0) ∨ k = (382,7951,0,0) ∨ k = (382,7951,1,0) ∨ k = (382,8000,0,0) ∨ k = (382,8010,0,0) ∨ k = (382,8015,3,0) ∨ k = (382,8058,0,0) ∨ k = (382,8064,0,0) ∨ k = (382,8064,1,0) ∨ k = (382,8064,3,0) ∨ k = (382,8064,6,0) ∨ k = (382,8064,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L7165S0O0.box = b := Option.some.inj (sourceP382L7165S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7165S0O0 p w inside
  · subst k
    have same : P382L7554S0O0.box = b := Option.some.inj (sourceP382L7554S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7554S0O0 p w inside
  · subst k
    have same : P382L7584S1O0.box = b := Option.some.inj (sourceP382L7584S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7584S1O0 p w inside
  · subst k
    have same : P382L7584S2O0.box = b := Option.some.inj (sourceP382L7584S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7584S2O0 p w inside
  · subst k
    have same : P382L7733S2O0.box = b := Option.some.inj (sourceP382L7733S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7733S2O0 p w inside
  · subst k
    have same : P382L7951S0O0.box = b := Option.some.inj (sourceP382L7951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7951S0O0 p w inside
  · subst k
    have same : P382L7951S1O0.box = b := Option.some.inj (sourceP382L7951S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L7951S1O0 p w inside
  · subst k
    have same : P382L8000S0O0.box = b := Option.some.inj (sourceP382L8000S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8000S0O0 p w inside
  · subst k
    have same : P382L8010S0O0.box = b := Option.some.inj (sourceP382L8010S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8010S0O0 p w inside
  · subst k
    have same : P382L8015S3O0.box = b := Option.some.inj (sourceP382L8015S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8015S3O0 p w inside
  · subst k
    have same : P382L8058S0O0.box = b := Option.some.inj (sourceP382L8058S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8058S0O0 p w inside
  · subst k
    have same : P382L8064S0O0.box = b := Option.some.inj (sourceP382L8064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8064S0O0 p w inside
  · subst k
    have same : P382L8064S1O0.box = b := Option.some.inj (sourceP382L8064S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8064S1O0 p w inside
  · subst k
    have same : P382L8064S3O0.box = b := Option.some.inj (sourceP382L8064S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8064S3O0 p w inside
  · subst k
    have same : P382L8064S6O0.box = b := Option.some.inj (sourceP382L8064S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8064S6O0 p w inside
  · subst k
    have same : P382L8064S7O0.box = b := Option.some.inj (sourceP382L8064S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0013.rowP382L8064S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0013
