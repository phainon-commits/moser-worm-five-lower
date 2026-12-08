import Cloud.Route.Crop.AppliedLinksPart0625Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,2085,0,0),P625L2085S0O0.box),((625,2085,1,0),P625L2085S1O0.box),((625,2085,2,0),P625L2085S2O0.box),((625,2085,3,0),P625L2085S3O0.box),((625,2085,8,0),P625L2085S8O0.box),((625,2093,4,0),P625L2093S4O0.box),((625,2101,4,0),P625L2101S4O0.box),((625,2127,0,0),P625L2127S0O0.box),((625,2127,1,0),P625L2127S1O0.box),((625,2294,0,0),P625L2294S0O0.box),((625,2294,1,0),P625L2294S1O0.box),((625,2334,0,0),P625L2334S0O0.box),((625,2334,2,0),P625L2334S2O0.box),((625,2350,0,0),P625L2350S0O0.box),((625,2350,1,0),P625L2350S1O0.box),((625,2350,4,0),P625L2350S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L2085S0O0 : source (625,2085,0,0) = some P625L2085S0O0.box := by decide +kernel
theorem sourceP625L2085S1O0 : source (625,2085,1,0) = some P625L2085S1O0.box := by decide +kernel
theorem sourceP625L2085S2O0 : source (625,2085,2,0) = some P625L2085S2O0.box := by decide +kernel
theorem sourceP625L2085S3O0 : source (625,2085,3,0) = some P625L2085S3O0.box := by decide +kernel
theorem sourceP625L2085S8O0 : source (625,2085,8,0) = some P625L2085S8O0.box := by decide +kernel
theorem sourceP625L2093S4O0 : source (625,2093,4,0) = some P625L2093S4O0.box := by decide +kernel
theorem sourceP625L2101S4O0 : source (625,2101,4,0) = some P625L2101S4O0.box := by decide +kernel
theorem sourceP625L2127S0O0 : source (625,2127,0,0) = some P625L2127S0O0.box := by decide +kernel
theorem sourceP625L2127S1O0 : source (625,2127,1,0) = some P625L2127S1O0.box := by decide +kernel
theorem sourceP625L2294S0O0 : source (625,2294,0,0) = some P625L2294S0O0.box := by decide +kernel
theorem sourceP625L2294S1O0 : source (625,2294,1,0) = some P625L2294S1O0.box := by decide +kernel
theorem sourceP625L2334S0O0 : source (625,2334,0,0) = some P625L2334S0O0.box := by decide +kernel
theorem sourceP625L2334S2O0 : source (625,2334,2,0) = some P625L2334S2O0.box := by decide +kernel
theorem sourceP625L2350S0O0 : source (625,2350,0,0) = some P625L2350S0O0.box := by decide +kernel
theorem sourceP625L2350S1O0 : source (625,2350,1,0) = some P625L2350S1O0.box := by decide +kernel
theorem sourceP625L2350S4O0 : source (625,2350,4,0) = some P625L2350S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,2085,0,0) ∨ k = (625,2085,1,0) ∨ k = (625,2085,2,0) ∨ k = (625,2085,3,0) ∨ k = (625,2085,8,0) ∨ k = (625,2093,4,0) ∨ k = (625,2101,4,0) ∨ k = (625,2127,0,0) ∨ k = (625,2127,1,0) ∨ k = (625,2294,0,0) ∨ k = (625,2294,1,0) ∨ k = (625,2334,0,0) ∨ k = (625,2334,2,0) ∨ k = (625,2350,0,0) ∨ k = (625,2350,1,0) ∨ k = (625,2350,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L2085S0O0.box = b := Option.some.inj (sourceP625L2085S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2085S0O0 p w inside
  · subst k
    have same : P625L2085S1O0.box = b := Option.some.inj (sourceP625L2085S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2085S1O0 p w inside
  · subst k
    have same : P625L2085S2O0.box = b := Option.some.inj (sourceP625L2085S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2085S2O0 p w inside
  · subst k
    have same : P625L2085S3O0.box = b := Option.some.inj (sourceP625L2085S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2085S3O0 p w inside
  · subst k
    have same : P625L2085S8O0.box = b := Option.some.inj (sourceP625L2085S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2085S8O0 p w inside
  · subst k
    have same : P625L2093S4O0.box = b := Option.some.inj (sourceP625L2093S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2093S4O0 p w inside
  · subst k
    have same : P625L2101S4O0.box = b := Option.some.inj (sourceP625L2101S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2101S4O0 p w inside
  · subst k
    have same : P625L2127S0O0.box = b := Option.some.inj (sourceP625L2127S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2127S0O0 p w inside
  · subst k
    have same : P625L2127S1O0.box = b := Option.some.inj (sourceP625L2127S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2127S1O0 p w inside
  · subst k
    have same : P625L2294S0O0.box = b := Option.some.inj (sourceP625L2294S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2294S0O0 p w inside
  · subst k
    have same : P625L2294S1O0.box = b := Option.some.inj (sourceP625L2294S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2294S1O0 p w inside
  · subst k
    have same : P625L2334S0O0.box = b := Option.some.inj (sourceP625L2334S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2334S0O0 p w inside
  · subst k
    have same : P625L2334S2O0.box = b := Option.some.inj (sourceP625L2334S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2334S2O0 p w inside
  · subst k
    have same : P625L2350S0O0.box = b := Option.some.inj (sourceP625L2350S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2350S0O0 p w inside
  · subst k
    have same : P625L2350S1O0.box = b := Option.some.inj (sourceP625L2350S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2350S1O0 p w inside
  · subst k
    have same : P625L2350S4O0.box = b := Option.some.inj (sourceP625L2350S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0014.rowP625L2350S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0014
