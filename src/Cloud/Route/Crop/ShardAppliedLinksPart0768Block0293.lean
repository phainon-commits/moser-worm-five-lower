import Cloud.Route.Crop.AppliedLinksPart0768Block0293
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0293
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36162,1,0),P768L36162S1O0.box),((768,36218,8,0),P768L36218S8O0.box),((768,36220,5,0),P768L36220S5O0.box),((768,36233,2,0),P768L36233S2O0.box),((768,36234,0,0),P768L36234S0O0.box),((768,36234,1,0),P768L36234S1O0.box),((768,36234,8,0),P768L36234S8O0.box),((768,36249,1,0),P768L36249S1O0.box),((768,36249,2,0),P768L36249S2O0.box),((768,36254,1,0),P768L36254S1O0.box),((768,36254,2,0),P768L36254S2O0.box),((768,36254,3,0),P768L36254S3O0.box),((768,36258,1,0),P768L36258S1O0.box),((768,36258,8,0),P768L36258S8O0.box),((768,36258,9,0),P768L36258S9O0.box),((768,36263,1,0),P768L36263S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36162S1O0 : source (768,36162,1,0) = some P768L36162S1O0.box := by decide +kernel
theorem sourceP768L36218S8O0 : source (768,36218,8,0) = some P768L36218S8O0.box := by decide +kernel
theorem sourceP768L36220S5O0 : source (768,36220,5,0) = some P768L36220S5O0.box := by decide +kernel
theorem sourceP768L36233S2O0 : source (768,36233,2,0) = some P768L36233S2O0.box := by decide +kernel
theorem sourceP768L36234S0O0 : source (768,36234,0,0) = some P768L36234S0O0.box := by decide +kernel
theorem sourceP768L36234S1O0 : source (768,36234,1,0) = some P768L36234S1O0.box := by decide +kernel
theorem sourceP768L36234S8O0 : source (768,36234,8,0) = some P768L36234S8O0.box := by decide +kernel
theorem sourceP768L36249S1O0 : source (768,36249,1,0) = some P768L36249S1O0.box := by decide +kernel
theorem sourceP768L36249S2O0 : source (768,36249,2,0) = some P768L36249S2O0.box := by decide +kernel
theorem sourceP768L36254S1O0 : source (768,36254,1,0) = some P768L36254S1O0.box := by decide +kernel
theorem sourceP768L36254S2O0 : source (768,36254,2,0) = some P768L36254S2O0.box := by decide +kernel
theorem sourceP768L36254S3O0 : source (768,36254,3,0) = some P768L36254S3O0.box := by decide +kernel
theorem sourceP768L36258S1O0 : source (768,36258,1,0) = some P768L36258S1O0.box := by decide +kernel
theorem sourceP768L36258S8O0 : source (768,36258,8,0) = some P768L36258S8O0.box := by decide +kernel
theorem sourceP768L36258S9O0 : source (768,36258,9,0) = some P768L36258S9O0.box := by decide +kernel
theorem sourceP768L36263S1O0 : source (768,36263,1,0) = some P768L36263S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36162,1,0) ∨ k = (768,36218,8,0) ∨ k = (768,36220,5,0) ∨ k = (768,36233,2,0) ∨ k = (768,36234,0,0) ∨ k = (768,36234,1,0) ∨ k = (768,36234,8,0) ∨ k = (768,36249,1,0) ∨ k = (768,36249,2,0) ∨ k = (768,36254,1,0) ∨ k = (768,36254,2,0) ∨ k = (768,36254,3,0) ∨ k = (768,36258,1,0) ∨ k = (768,36258,8,0) ∨ k = (768,36258,9,0) ∨ k = (768,36263,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36162S1O0.box = b := Option.some.inj (sourceP768L36162S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36162S1O0 p w inside
  · subst k
    have same : P768L36218S8O0.box = b := Option.some.inj (sourceP768L36218S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36218S8O0 p w inside
  · subst k
    have same : P768L36220S5O0.box = b := Option.some.inj (sourceP768L36220S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36220S5O0 p w inside
  · subst k
    have same : P768L36233S2O0.box = b := Option.some.inj (sourceP768L36233S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36233S2O0 p w inside
  · subst k
    have same : P768L36234S0O0.box = b := Option.some.inj (sourceP768L36234S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36234S0O0 p w inside
  · subst k
    have same : P768L36234S1O0.box = b := Option.some.inj (sourceP768L36234S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36234S1O0 p w inside
  · subst k
    have same : P768L36234S8O0.box = b := Option.some.inj (sourceP768L36234S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36234S8O0 p w inside
  · subst k
    have same : P768L36249S1O0.box = b := Option.some.inj (sourceP768L36249S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36249S1O0 p w inside
  · subst k
    have same : P768L36249S2O0.box = b := Option.some.inj (sourceP768L36249S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36249S2O0 p w inside
  · subst k
    have same : P768L36254S1O0.box = b := Option.some.inj (sourceP768L36254S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36254S1O0 p w inside
  · subst k
    have same : P768L36254S2O0.box = b := Option.some.inj (sourceP768L36254S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36254S2O0 p w inside
  · subst k
    have same : P768L36254S3O0.box = b := Option.some.inj (sourceP768L36254S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36254S3O0 p w inside
  · subst k
    have same : P768L36258S1O0.box = b := Option.some.inj (sourceP768L36258S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36258S1O0 p w inside
  · subst k
    have same : P768L36258S8O0.box = b := Option.some.inj (sourceP768L36258S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36258S8O0 p w inside
  · subst k
    have same : P768L36258S9O0.box = b := Option.some.inj (sourceP768L36258S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36258S9O0 p w inside
  · subst k
    have same : P768L36263S1O0.box = b := Option.some.inj (sourceP768L36263S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0293.rowP768L36263S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0293
