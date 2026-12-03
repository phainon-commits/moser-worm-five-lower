import Cloud.Route.Crop.AppliedLinksPart0864Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((864,1046,3,0),P864L1046S3O0.box),((864,1046,4,0),P864L1046S4O0.box),((864,1384,3,0),P864L1384S3O0.box),((864,1449,0,0),P864L1449S0O0.box),((864,1855,0,0),P864L1855S0O0.box),((864,1855,1,0),P864L1855S1O0.box),((864,1950,0,0),P864L1950S0O0.box),((864,1950,1,0),P864L1950S1O0.box),((864,3016,1,0),P864L3016S1O0.box),((864,3075,3,0),P864L3075S3O0.box),((864,3075,4,0),P864L3075S4O0.box),((864,3075,5,0),P864L3075S5O0.box),((864,3075,6,0),P864L3075S6O0.box),((864,3075,7,0),P864L3075S7O0.box),((864,3075,8,0),P864L3075S8O0.box),((864,3092,0,0),P864L3092S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP864L1046S3O0 : source (864,1046,3,0) = some P864L1046S3O0.box := by decide +kernel
theorem sourceP864L1046S4O0 : source (864,1046,4,0) = some P864L1046S4O0.box := by decide +kernel
theorem sourceP864L1384S3O0 : source (864,1384,3,0) = some P864L1384S3O0.box := by decide +kernel
theorem sourceP864L1449S0O0 : source (864,1449,0,0) = some P864L1449S0O0.box := by decide +kernel
theorem sourceP864L1855S0O0 : source (864,1855,0,0) = some P864L1855S0O0.box := by decide +kernel
theorem sourceP864L1855S1O0 : source (864,1855,1,0) = some P864L1855S1O0.box := by decide +kernel
theorem sourceP864L1950S0O0 : source (864,1950,0,0) = some P864L1950S0O0.box := by decide +kernel
theorem sourceP864L1950S1O0 : source (864,1950,1,0) = some P864L1950S1O0.box := by decide +kernel
theorem sourceP864L3016S1O0 : source (864,3016,1,0) = some P864L3016S1O0.box := by decide +kernel
theorem sourceP864L3075S3O0 : source (864,3075,3,0) = some P864L3075S3O0.box := by decide +kernel
theorem sourceP864L3075S4O0 : source (864,3075,4,0) = some P864L3075S4O0.box := by decide +kernel
theorem sourceP864L3075S5O0 : source (864,3075,5,0) = some P864L3075S5O0.box := by decide +kernel
theorem sourceP864L3075S6O0 : source (864,3075,6,0) = some P864L3075S6O0.box := by decide +kernel
theorem sourceP864L3075S7O0 : source (864,3075,7,0) = some P864L3075S7O0.box := by decide +kernel
theorem sourceP864L3075S8O0 : source (864,3075,8,0) = some P864L3075S8O0.box := by decide +kernel
theorem sourceP864L3092S0O0 : source (864,3092,0,0) = some P864L3092S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (864,1046,3,0) ∨ k = (864,1046,4,0) ∨ k = (864,1384,3,0) ∨ k = (864,1449,0,0) ∨ k = (864,1855,0,0) ∨ k = (864,1855,1,0) ∨ k = (864,1950,0,0) ∨ k = (864,1950,1,0) ∨ k = (864,3016,1,0) ∨ k = (864,3075,3,0) ∨ k = (864,3075,4,0) ∨ k = (864,3075,5,0) ∨ k = (864,3075,6,0) ∨ k = (864,3075,7,0) ∨ k = (864,3075,8,0) ∨ k = (864,3092,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0864.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P864L1046S3O0.box = b := Option.some.inj (sourceP864L1046S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1046S3O0 p w inside
  · subst k
    have same : P864L1046S4O0.box = b := Option.some.inj (sourceP864L1046S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1046S4O0 p w inside
  · subst k
    have same : P864L1384S3O0.box = b := Option.some.inj (sourceP864L1384S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1384S3O0 p w inside
  · subst k
    have same : P864L1449S0O0.box = b := Option.some.inj (sourceP864L1449S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1449S0O0 p w inside
  · subst k
    have same : P864L1855S0O0.box = b := Option.some.inj (sourceP864L1855S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1855S0O0 p w inside
  · subst k
    have same : P864L1855S1O0.box = b := Option.some.inj (sourceP864L1855S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1855S1O0 p w inside
  · subst k
    have same : P864L1950S0O0.box = b := Option.some.inj (sourceP864L1950S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1950S0O0 p w inside
  · subst k
    have same : P864L1950S1O0.box = b := Option.some.inj (sourceP864L1950S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L1950S1O0 p w inside
  · subst k
    have same : P864L3016S1O0.box = b := Option.some.inj (sourceP864L3016S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3016S1O0 p w inside
  · subst k
    have same : P864L3075S3O0.box = b := Option.some.inj (sourceP864L3075S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S3O0 p w inside
  · subst k
    have same : P864L3075S4O0.box = b := Option.some.inj (sourceP864L3075S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S4O0 p w inside
  · subst k
    have same : P864L3075S5O0.box = b := Option.some.inj (sourceP864L3075S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S5O0 p w inside
  · subst k
    have same : P864L3075S6O0.box = b := Option.some.inj (sourceP864L3075S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S6O0 p w inside
  · subst k
    have same : P864L3075S7O0.box = b := Option.some.inj (sourceP864L3075S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S7O0 p w inside
  · subst k
    have same : P864L3075S8O0.box = b := Option.some.inj (sourceP864L3075S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3075S8O0 p w inside
  · subst k
    have same : P864L3092S0O0.box = b := Option.some.inj (sourceP864L3092S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0864Block0001.rowP864L3092S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0864Block0001
