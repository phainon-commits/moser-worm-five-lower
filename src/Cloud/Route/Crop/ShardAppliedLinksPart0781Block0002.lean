import Cloud.Route.Crop.AppliedLinksPart0781Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((781,139,8,0),P781L139S8O0.box),((781,139,9,0),P781L139S9O0.box),((781,205,0,0),P781L205S0O0.box),((781,205,1,0),P781L205S1O0.box),((781,205,2,0),P781L205S2O0.box),((781,205,3,0),P781L205S3O0.box),((781,205,4,0),P781L205S4O0.box),((781,250,0,0),P781L250S0O0.box),((781,250,1,0),P781L250S1O0.box),((781,250,2,0),P781L250S2O0.box),((781,250,3,0),P781L250S3O0.box),((781,329,0,0),P781L329S0O0.box),((781,329,1,0),P781L329S1O0.box),((781,697,0,0),P781L697S0O0.box),((781,697,1,0),P781L697S1O0.box),((781,822,0,0),P781L822S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP781L139S8O0 : source (781,139,8,0) = some P781L139S8O0.box := by decide +kernel
theorem sourceP781L139S9O0 : source (781,139,9,0) = some P781L139S9O0.box := by decide +kernel
theorem sourceP781L205S0O0 : source (781,205,0,0) = some P781L205S0O0.box := by decide +kernel
theorem sourceP781L205S1O0 : source (781,205,1,0) = some P781L205S1O0.box := by decide +kernel
theorem sourceP781L205S2O0 : source (781,205,2,0) = some P781L205S2O0.box := by decide +kernel
theorem sourceP781L205S3O0 : source (781,205,3,0) = some P781L205S3O0.box := by decide +kernel
theorem sourceP781L205S4O0 : source (781,205,4,0) = some P781L205S4O0.box := by decide +kernel
theorem sourceP781L250S0O0 : source (781,250,0,0) = some P781L250S0O0.box := by decide +kernel
theorem sourceP781L250S1O0 : source (781,250,1,0) = some P781L250S1O0.box := by decide +kernel
theorem sourceP781L250S2O0 : source (781,250,2,0) = some P781L250S2O0.box := by decide +kernel
theorem sourceP781L250S3O0 : source (781,250,3,0) = some P781L250S3O0.box := by decide +kernel
theorem sourceP781L329S0O0 : source (781,329,0,0) = some P781L329S0O0.box := by decide +kernel
theorem sourceP781L329S1O0 : source (781,329,1,0) = some P781L329S1O0.box := by decide +kernel
theorem sourceP781L697S0O0 : source (781,697,0,0) = some P781L697S0O0.box := by decide +kernel
theorem sourceP781L697S1O0 : source (781,697,1,0) = some P781L697S1O0.box := by decide +kernel
theorem sourceP781L822S0O0 : source (781,822,0,0) = some P781L822S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (781,139,8,0) ∨ k = (781,139,9,0) ∨ k = (781,205,0,0) ∨ k = (781,205,1,0) ∨ k = (781,205,2,0) ∨ k = (781,205,3,0) ∨ k = (781,205,4,0) ∨ k = (781,250,0,0) ∨ k = (781,250,1,0) ∨ k = (781,250,2,0) ∨ k = (781,250,3,0) ∨ k = (781,329,0,0) ∨ k = (781,329,1,0) ∨ k = (781,697,0,0) ∨ k = (781,697,1,0) ∨ k = (781,822,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0781.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P781L139S8O0.box = b := Option.some.inj (sourceP781L139S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L139S8O0 p w inside
  · subst k
    have same : P781L139S9O0.box = b := Option.some.inj (sourceP781L139S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L139S9O0 p w inside
  · subst k
    have same : P781L205S0O0.box = b := Option.some.inj (sourceP781L205S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L205S0O0 p w inside
  · subst k
    have same : P781L205S1O0.box = b := Option.some.inj (sourceP781L205S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L205S1O0 p w inside
  · subst k
    have same : P781L205S2O0.box = b := Option.some.inj (sourceP781L205S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L205S2O0 p w inside
  · subst k
    have same : P781L205S3O0.box = b := Option.some.inj (sourceP781L205S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L205S3O0 p w inside
  · subst k
    have same : P781L205S4O0.box = b := Option.some.inj (sourceP781L205S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L205S4O0 p w inside
  · subst k
    have same : P781L250S0O0.box = b := Option.some.inj (sourceP781L250S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L250S0O0 p w inside
  · subst k
    have same : P781L250S1O0.box = b := Option.some.inj (sourceP781L250S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L250S1O0 p w inside
  · subst k
    have same : P781L250S2O0.box = b := Option.some.inj (sourceP781L250S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L250S2O0 p w inside
  · subst k
    have same : P781L250S3O0.box = b := Option.some.inj (sourceP781L250S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L250S3O0 p w inside
  · subst k
    have same : P781L329S0O0.box = b := Option.some.inj (sourceP781L329S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L329S0O0 p w inside
  · subst k
    have same : P781L329S1O0.box = b := Option.some.inj (sourceP781L329S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L329S1O0 p w inside
  · subst k
    have same : P781L697S0O0.box = b := Option.some.inj (sourceP781L697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L697S0O0 p w inside
  · subst k
    have same : P781L697S1O0.box = b := Option.some.inj (sourceP781L697S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L697S1O0 p w inside
  · subst k
    have same : P781L822S0O0.box = b := Option.some.inj (sourceP781L822S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0781Block0002.rowP781L822S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0781Block0002
