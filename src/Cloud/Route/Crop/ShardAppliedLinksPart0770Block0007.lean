import Cloud.Route.Crop.AppliedLinksPart0770Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,3136,1,0),P770L3136S1O0.box),((770,3136,2,0),P770L3136S2O0.box),((770,3136,3,0),P770L3136S3O0.box),((770,3136,5,0),P770L3136S5O0.box),((770,3143,0,0),P770L3143S0O0.box),((770,3143,1,0),P770L3143S1O0.box),((770,3864,0,0),P770L3864S0O0.box),((770,3864,1,0),P770L3864S1O0.box),((770,4198,1,0),P770L4198S1O0.box),((770,4198,2,0),P770L4198S2O0.box),((770,4198,3,0),P770L4198S3O0.box),((770,4198,4,0),P770L4198S4O0.box),((770,4274,0,0),P770L4274S0O0.box),((770,4274,1,0),P770L4274S1O0.box),((770,4274,2,0),P770L4274S2O0.box),((770,4274,3,0),P770L4274S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L3136S1O0 : source (770,3136,1,0) = some P770L3136S1O0.box := by decide +kernel
theorem sourceP770L3136S2O0 : source (770,3136,2,0) = some P770L3136S2O0.box := by decide +kernel
theorem sourceP770L3136S3O0 : source (770,3136,3,0) = some P770L3136S3O0.box := by decide +kernel
theorem sourceP770L3136S5O0 : source (770,3136,5,0) = some P770L3136S5O0.box := by decide +kernel
theorem sourceP770L3143S0O0 : source (770,3143,0,0) = some P770L3143S0O0.box := by decide +kernel
theorem sourceP770L3143S1O0 : source (770,3143,1,0) = some P770L3143S1O0.box := by decide +kernel
theorem sourceP770L3864S0O0 : source (770,3864,0,0) = some P770L3864S0O0.box := by decide +kernel
theorem sourceP770L3864S1O0 : source (770,3864,1,0) = some P770L3864S1O0.box := by decide +kernel
theorem sourceP770L4198S1O0 : source (770,4198,1,0) = some P770L4198S1O0.box := by decide +kernel
theorem sourceP770L4198S2O0 : source (770,4198,2,0) = some P770L4198S2O0.box := by decide +kernel
theorem sourceP770L4198S3O0 : source (770,4198,3,0) = some P770L4198S3O0.box := by decide +kernel
theorem sourceP770L4198S4O0 : source (770,4198,4,0) = some P770L4198S4O0.box := by decide +kernel
theorem sourceP770L4274S0O0 : source (770,4274,0,0) = some P770L4274S0O0.box := by decide +kernel
theorem sourceP770L4274S1O0 : source (770,4274,1,0) = some P770L4274S1O0.box := by decide +kernel
theorem sourceP770L4274S2O0 : source (770,4274,2,0) = some P770L4274S2O0.box := by decide +kernel
theorem sourceP770L4274S3O0 : source (770,4274,3,0) = some P770L4274S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,3136,1,0) ∨ k = (770,3136,2,0) ∨ k = (770,3136,3,0) ∨ k = (770,3136,5,0) ∨ k = (770,3143,0,0) ∨ k = (770,3143,1,0) ∨ k = (770,3864,0,0) ∨ k = (770,3864,1,0) ∨ k = (770,4198,1,0) ∨ k = (770,4198,2,0) ∨ k = (770,4198,3,0) ∨ k = (770,4198,4,0) ∨ k = (770,4274,0,0) ∨ k = (770,4274,1,0) ∨ k = (770,4274,2,0) ∨ k = (770,4274,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L3136S1O0.box = b := Option.some.inj (sourceP770L3136S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3136S1O0 p w inside
  · subst k
    have same : P770L3136S2O0.box = b := Option.some.inj (sourceP770L3136S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3136S2O0 p w inside
  · subst k
    have same : P770L3136S3O0.box = b := Option.some.inj (sourceP770L3136S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3136S3O0 p w inside
  · subst k
    have same : P770L3136S5O0.box = b := Option.some.inj (sourceP770L3136S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3136S5O0 p w inside
  · subst k
    have same : P770L3143S0O0.box = b := Option.some.inj (sourceP770L3143S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3143S0O0 p w inside
  · subst k
    have same : P770L3143S1O0.box = b := Option.some.inj (sourceP770L3143S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3143S1O0 p w inside
  · subst k
    have same : P770L3864S0O0.box = b := Option.some.inj (sourceP770L3864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3864S0O0 p w inside
  · subst k
    have same : P770L3864S1O0.box = b := Option.some.inj (sourceP770L3864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L3864S1O0 p w inside
  · subst k
    have same : P770L4198S1O0.box = b := Option.some.inj (sourceP770L4198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4198S1O0 p w inside
  · subst k
    have same : P770L4198S2O0.box = b := Option.some.inj (sourceP770L4198S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4198S2O0 p w inside
  · subst k
    have same : P770L4198S3O0.box = b := Option.some.inj (sourceP770L4198S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4198S3O0 p w inside
  · subst k
    have same : P770L4198S4O0.box = b := Option.some.inj (sourceP770L4198S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4198S4O0 p w inside
  · subst k
    have same : P770L4274S0O0.box = b := Option.some.inj (sourceP770L4274S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4274S0O0 p w inside
  · subst k
    have same : P770L4274S1O0.box = b := Option.some.inj (sourceP770L4274S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4274S1O0 p w inside
  · subst k
    have same : P770L4274S2O0.box = b := Option.some.inj (sourceP770L4274S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4274S2O0 p w inside
  · subst k
    have same : P770L4274S3O0.box = b := Option.some.inj (sourceP770L4274S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0007.rowP770L4274S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0007
