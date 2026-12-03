import Cloud.Route.Crop.AppliedLinksPart0000Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,1510,0,0),P0L1510S0O0.box),((0,1514,0,0),P0L1514S0O0.box),((0,1514,1,0),P0L1514S1O0.box),((0,1514,2,0),P0L1514S2O0.box),((0,1514,3,0),P0L1514S3O0.box),((0,2061,0,0),P0L2061S0O0.box),((0,2061,1,0),P0L2061S1O0.box),((0,2075,0,0),P0L2075S0O0.box),((0,2075,1,0),P0L2075S1O0.box),((0,2075,2,0),P0L2075S2O0.box),((0,2102,0,0),P0L2102S0O0.box),((0,2102,1,0),P0L2102S1O0.box),((0,2163,0,0),P0L2163S0O0.box),((0,2163,1,0),P0L2163S1O0.box),((0,2591,0,0),P0L2591S0O0.box),((0,2591,1,0),P0L2591S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L1510S0O0 : source (0,1510,0,0) = some P0L1510S0O0.box := by decide +kernel
theorem sourceP0L1514S0O0 : source (0,1514,0,0) = some P0L1514S0O0.box := by decide +kernel
theorem sourceP0L1514S1O0 : source (0,1514,1,0) = some P0L1514S1O0.box := by decide +kernel
theorem sourceP0L1514S2O0 : source (0,1514,2,0) = some P0L1514S2O0.box := by decide +kernel
theorem sourceP0L1514S3O0 : source (0,1514,3,0) = some P0L1514S3O0.box := by decide +kernel
theorem sourceP0L2061S0O0 : source (0,2061,0,0) = some P0L2061S0O0.box := by decide +kernel
theorem sourceP0L2061S1O0 : source (0,2061,1,0) = some P0L2061S1O0.box := by decide +kernel
theorem sourceP0L2075S0O0 : source (0,2075,0,0) = some P0L2075S0O0.box := by decide +kernel
theorem sourceP0L2075S1O0 : source (0,2075,1,0) = some P0L2075S1O0.box := by decide +kernel
theorem sourceP0L2075S2O0 : source (0,2075,2,0) = some P0L2075S2O0.box := by decide +kernel
theorem sourceP0L2102S0O0 : source (0,2102,0,0) = some P0L2102S0O0.box := by decide +kernel
theorem sourceP0L2102S1O0 : source (0,2102,1,0) = some P0L2102S1O0.box := by decide +kernel
theorem sourceP0L2163S0O0 : source (0,2163,0,0) = some P0L2163S0O0.box := by decide +kernel
theorem sourceP0L2163S1O0 : source (0,2163,1,0) = some P0L2163S1O0.box := by decide +kernel
theorem sourceP0L2591S0O0 : source (0,2591,0,0) = some P0L2591S0O0.box := by decide +kernel
theorem sourceP0L2591S1O0 : source (0,2591,1,0) = some P0L2591S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,1510,0,0) ∨ k = (0,1514,0,0) ∨ k = (0,1514,1,0) ∨ k = (0,1514,2,0) ∨ k = (0,1514,3,0) ∨ k = (0,2061,0,0) ∨ k = (0,2061,1,0) ∨ k = (0,2075,0,0) ∨ k = (0,2075,1,0) ∨ k = (0,2075,2,0) ∨ k = (0,2102,0,0) ∨ k = (0,2102,1,0) ∨ k = (0,2163,0,0) ∨ k = (0,2163,1,0) ∨ k = (0,2591,0,0) ∨ k = (0,2591,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L1510S0O0.box = b := Option.some.inj (sourceP0L1510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L1510S0O0 p w inside
  · subst k
    have same : P0L1514S0O0.box = b := Option.some.inj (sourceP0L1514S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L1514S0O0 p w inside
  · subst k
    have same : P0L1514S1O0.box = b := Option.some.inj (sourceP0L1514S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L1514S1O0 p w inside
  · subst k
    have same : P0L1514S2O0.box = b := Option.some.inj (sourceP0L1514S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L1514S2O0 p w inside
  · subst k
    have same : P0L1514S3O0.box = b := Option.some.inj (sourceP0L1514S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L1514S3O0 p w inside
  · subst k
    have same : P0L2061S0O0.box = b := Option.some.inj (sourceP0L2061S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2061S0O0 p w inside
  · subst k
    have same : P0L2061S1O0.box = b := Option.some.inj (sourceP0L2061S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2061S1O0 p w inside
  · subst k
    have same : P0L2075S0O0.box = b := Option.some.inj (sourceP0L2075S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2075S0O0 p w inside
  · subst k
    have same : P0L2075S1O0.box = b := Option.some.inj (sourceP0L2075S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2075S1O0 p w inside
  · subst k
    have same : P0L2075S2O0.box = b := Option.some.inj (sourceP0L2075S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2075S2O0 p w inside
  · subst k
    have same : P0L2102S0O0.box = b := Option.some.inj (sourceP0L2102S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2102S0O0 p w inside
  · subst k
    have same : P0L2102S1O0.box = b := Option.some.inj (sourceP0L2102S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2102S1O0 p w inside
  · subst k
    have same : P0L2163S0O0.box = b := Option.some.inj (sourceP0L2163S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2163S0O0 p w inside
  · subst k
    have same : P0L2163S1O0.box = b := Option.some.inj (sourceP0L2163S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2163S1O0 p w inside
  · subst k
    have same : P0L2591S0O0.box = b := Option.some.inj (sourceP0L2591S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2591S0O0 p w inside
  · subst k
    have same : P0L2591S1O0.box = b := Option.some.inj (sourceP0L2591S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0002.rowP0L2591S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0002
