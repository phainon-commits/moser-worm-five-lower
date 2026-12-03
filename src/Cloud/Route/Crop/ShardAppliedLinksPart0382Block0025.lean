import Cloud.Route.Crop.AppliedLinksPart0382Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,12647,0,0),P382L12647S0O0.box),((382,12647,1,0),P382L12647S1O0.box),((382,12668,0,0),P382L12668S0O0.box),((382,12686,0,0),P382L12686S0O0.box),((382,12686,1,0),P382L12686S1O0.box),((382,12686,2,0),P382L12686S2O0.box),((382,12755,1,0),P382L12755S1O0.box),((382,12755,2,0),P382L12755S2O0.box),((382,13446,0,0),P382L13446S0O0.box),((382,13446,1,0),P382L13446S1O0.box),((382,13446,2,0),P382L13446S2O0.box),((382,13446,3,0),P382L13446S3O0.box),((382,13450,0,0),P382L13450S0O0.box),((382,13450,1,0),P382L13450S1O0.box),((382,13450,2,0),P382L13450S2O0.box),((382,13450,3,0),P382L13450S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L12647S0O0 : source (382,12647,0,0) = some P382L12647S0O0.box := by decide +kernel
theorem sourceP382L12647S1O0 : source (382,12647,1,0) = some P382L12647S1O0.box := by decide +kernel
theorem sourceP382L12668S0O0 : source (382,12668,0,0) = some P382L12668S0O0.box := by decide +kernel
theorem sourceP382L12686S0O0 : source (382,12686,0,0) = some P382L12686S0O0.box := by decide +kernel
theorem sourceP382L12686S1O0 : source (382,12686,1,0) = some P382L12686S1O0.box := by decide +kernel
theorem sourceP382L12686S2O0 : source (382,12686,2,0) = some P382L12686S2O0.box := by decide +kernel
theorem sourceP382L12755S1O0 : source (382,12755,1,0) = some P382L12755S1O0.box := by decide +kernel
theorem sourceP382L12755S2O0 : source (382,12755,2,0) = some P382L12755S2O0.box := by decide +kernel
theorem sourceP382L13446S0O0 : source (382,13446,0,0) = some P382L13446S0O0.box := by decide +kernel
theorem sourceP382L13446S1O0 : source (382,13446,1,0) = some P382L13446S1O0.box := by decide +kernel
theorem sourceP382L13446S2O0 : source (382,13446,2,0) = some P382L13446S2O0.box := by decide +kernel
theorem sourceP382L13446S3O0 : source (382,13446,3,0) = some P382L13446S3O0.box := by decide +kernel
theorem sourceP382L13450S0O0 : source (382,13450,0,0) = some P382L13450S0O0.box := by decide +kernel
theorem sourceP382L13450S1O0 : source (382,13450,1,0) = some P382L13450S1O0.box := by decide +kernel
theorem sourceP382L13450S2O0 : source (382,13450,2,0) = some P382L13450S2O0.box := by decide +kernel
theorem sourceP382L13450S3O0 : source (382,13450,3,0) = some P382L13450S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,12647,0,0) ∨ k = (382,12647,1,0) ∨ k = (382,12668,0,0) ∨ k = (382,12686,0,0) ∨ k = (382,12686,1,0) ∨ k = (382,12686,2,0) ∨ k = (382,12755,1,0) ∨ k = (382,12755,2,0) ∨ k = (382,13446,0,0) ∨ k = (382,13446,1,0) ∨ k = (382,13446,2,0) ∨ k = (382,13446,3,0) ∨ k = (382,13450,0,0) ∨ k = (382,13450,1,0) ∨ k = (382,13450,2,0) ∨ k = (382,13450,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L12647S0O0.box = b := Option.some.inj (sourceP382L12647S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12647S0O0 p w inside
  · subst k
    have same : P382L12647S1O0.box = b := Option.some.inj (sourceP382L12647S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12647S1O0 p w inside
  · subst k
    have same : P382L12668S0O0.box = b := Option.some.inj (sourceP382L12668S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12668S0O0 p w inside
  · subst k
    have same : P382L12686S0O0.box = b := Option.some.inj (sourceP382L12686S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12686S0O0 p w inside
  · subst k
    have same : P382L12686S1O0.box = b := Option.some.inj (sourceP382L12686S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12686S1O0 p w inside
  · subst k
    have same : P382L12686S2O0.box = b := Option.some.inj (sourceP382L12686S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12686S2O0 p w inside
  · subst k
    have same : P382L12755S1O0.box = b := Option.some.inj (sourceP382L12755S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12755S1O0 p w inside
  · subst k
    have same : P382L12755S2O0.box = b := Option.some.inj (sourceP382L12755S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L12755S2O0 p w inside
  · subst k
    have same : P382L13446S0O0.box = b := Option.some.inj (sourceP382L13446S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13446S0O0 p w inside
  · subst k
    have same : P382L13446S1O0.box = b := Option.some.inj (sourceP382L13446S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13446S1O0 p w inside
  · subst k
    have same : P382L13446S2O0.box = b := Option.some.inj (sourceP382L13446S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13446S2O0 p w inside
  · subst k
    have same : P382L13446S3O0.box = b := Option.some.inj (sourceP382L13446S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13446S3O0 p w inside
  · subst k
    have same : P382L13450S0O0.box = b := Option.some.inj (sourceP382L13450S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13450S0O0 p w inside
  · subst k
    have same : P382L13450S1O0.box = b := Option.some.inj (sourceP382L13450S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13450S1O0 p w inside
  · subst k
    have same : P382L13450S2O0.box = b := Option.some.inj (sourceP382L13450S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13450S2O0 p w inside
  · subst k
    have same : P382L13450S3O0.box = b := Option.some.inj (sourceP382L13450S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0025.rowP382L13450S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0025
