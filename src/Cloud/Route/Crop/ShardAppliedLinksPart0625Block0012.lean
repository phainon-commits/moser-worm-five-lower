import Cloud.Route.Crop.AppliedLinksPart0625Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,1935,0,0),P625L1935S0O0.box),((625,1935,1,0),P625L1935S1O0.box),((625,1945,0,0),P625L1945S0O0.box),((625,1948,0,0),P625L1948S0O0.box),((625,1949,0,0),P625L1949S0O0.box),((625,1951,0,0),P625L1951S0O0.box),((625,1951,1,0),P625L1951S1O0.box),((625,1953,0,0),P625L1953S0O0.box),((625,1964,0,0),P625L1964S0O0.box),((625,1964,4,0),P625L1964S4O0.box),((625,1964,5,0),P625L1964S5O0.box),((625,1970,6,0),P625L1970S6O0.box),((625,1976,0,0),P625L1976S0O0.box),((625,1981,5,0),P625L1981S5O0.box),((625,1986,0,0),P625L1986S0O0.box),((625,1986,1,0),P625L1986S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L1935S0O0 : source (625,1935,0,0) = some P625L1935S0O0.box := by decide +kernel
theorem sourceP625L1935S1O0 : source (625,1935,1,0) = some P625L1935S1O0.box := by decide +kernel
theorem sourceP625L1945S0O0 : source (625,1945,0,0) = some P625L1945S0O0.box := by decide +kernel
theorem sourceP625L1948S0O0 : source (625,1948,0,0) = some P625L1948S0O0.box := by decide +kernel
theorem sourceP625L1949S0O0 : source (625,1949,0,0) = some P625L1949S0O0.box := by decide +kernel
theorem sourceP625L1951S0O0 : source (625,1951,0,0) = some P625L1951S0O0.box := by decide +kernel
theorem sourceP625L1951S1O0 : source (625,1951,1,0) = some P625L1951S1O0.box := by decide +kernel
theorem sourceP625L1953S0O0 : source (625,1953,0,0) = some P625L1953S0O0.box := by decide +kernel
theorem sourceP625L1964S0O0 : source (625,1964,0,0) = some P625L1964S0O0.box := by decide +kernel
theorem sourceP625L1964S4O0 : source (625,1964,4,0) = some P625L1964S4O0.box := by decide +kernel
theorem sourceP625L1964S5O0 : source (625,1964,5,0) = some P625L1964S5O0.box := by decide +kernel
theorem sourceP625L1970S6O0 : source (625,1970,6,0) = some P625L1970S6O0.box := by decide +kernel
theorem sourceP625L1976S0O0 : source (625,1976,0,0) = some P625L1976S0O0.box := by decide +kernel
theorem sourceP625L1981S5O0 : source (625,1981,5,0) = some P625L1981S5O0.box := by decide +kernel
theorem sourceP625L1986S0O0 : source (625,1986,0,0) = some P625L1986S0O0.box := by decide +kernel
theorem sourceP625L1986S1O0 : source (625,1986,1,0) = some P625L1986S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,1935,0,0) ∨ k = (625,1935,1,0) ∨ k = (625,1945,0,0) ∨ k = (625,1948,0,0) ∨ k = (625,1949,0,0) ∨ k = (625,1951,0,0) ∨ k = (625,1951,1,0) ∨ k = (625,1953,0,0) ∨ k = (625,1964,0,0) ∨ k = (625,1964,4,0) ∨ k = (625,1964,5,0) ∨ k = (625,1970,6,0) ∨ k = (625,1976,0,0) ∨ k = (625,1981,5,0) ∨ k = (625,1986,0,0) ∨ k = (625,1986,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L1935S0O0.box = b := Option.some.inj (sourceP625L1935S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1935S0O0 p w inside
  · subst k
    have same : P625L1935S1O0.box = b := Option.some.inj (sourceP625L1935S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1935S1O0 p w inside
  · subst k
    have same : P625L1945S0O0.box = b := Option.some.inj (sourceP625L1945S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1945S0O0 p w inside
  · subst k
    have same : P625L1948S0O0.box = b := Option.some.inj (sourceP625L1948S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1948S0O0 p w inside
  · subst k
    have same : P625L1949S0O0.box = b := Option.some.inj (sourceP625L1949S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1949S0O0 p w inside
  · subst k
    have same : P625L1951S0O0.box = b := Option.some.inj (sourceP625L1951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1951S0O0 p w inside
  · subst k
    have same : P625L1951S1O0.box = b := Option.some.inj (sourceP625L1951S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1951S1O0 p w inside
  · subst k
    have same : P625L1953S0O0.box = b := Option.some.inj (sourceP625L1953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1953S0O0 p w inside
  · subst k
    have same : P625L1964S0O0.box = b := Option.some.inj (sourceP625L1964S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1964S0O0 p w inside
  · subst k
    have same : P625L1964S4O0.box = b := Option.some.inj (sourceP625L1964S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1964S4O0 p w inside
  · subst k
    have same : P625L1964S5O0.box = b := Option.some.inj (sourceP625L1964S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1964S5O0 p w inside
  · subst k
    have same : P625L1970S6O0.box = b := Option.some.inj (sourceP625L1970S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1970S6O0 p w inside
  · subst k
    have same : P625L1976S0O0.box = b := Option.some.inj (sourceP625L1976S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1976S0O0 p w inside
  · subst k
    have same : P625L1981S5O0.box = b := Option.some.inj (sourceP625L1981S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1981S5O0 p w inside
  · subst k
    have same : P625L1986S0O0.box = b := Option.some.inj (sourceP625L1986S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1986S0O0 p w inside
  · subst k
    have same : P625L1986S1O0.box = b := Option.some.inj (sourceP625L1986S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0012.rowP625L1986S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0012
