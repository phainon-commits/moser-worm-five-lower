import Cloud.Route.Crop.AppliedLinksPart0894Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((894,3461,13,0),P894L3461S13O0.box),((894,3462,0,0),P894L3462S0O0.box),((894,3462,1,0),P894L3462S1O0.box),((894,3462,2,0),P894L3462S2O0.box),((894,4184,0,0),P894L4184S0O0.box),((894,4579,0,0),P894L4579S0O0.box),((894,4579,1,0),P894L4579S1O0.box),((894,4579,2,0),P894L4579S2O0.box),((894,4842,0,0),P894L4842S0O0.box),((894,4842,1,0),P894L4842S1O0.box),((894,5017,0,0),P894L5017S0O0.box),((894,5017,1,0),P894L5017S1O0.box),((894,5017,2,0),P894L5017S2O0.box),((894,5017,3,0),P894L5017S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP894L3461S13O0 : source (894,3461,13,0) = some P894L3461S13O0.box := by decide +kernel
theorem sourceP894L3462S0O0 : source (894,3462,0,0) = some P894L3462S0O0.box := by decide +kernel
theorem sourceP894L3462S1O0 : source (894,3462,1,0) = some P894L3462S1O0.box := by decide +kernel
theorem sourceP894L3462S2O0 : source (894,3462,2,0) = some P894L3462S2O0.box := by decide +kernel
theorem sourceP894L4184S0O0 : source (894,4184,0,0) = some P894L4184S0O0.box := by decide +kernel
theorem sourceP894L4579S0O0 : source (894,4579,0,0) = some P894L4579S0O0.box := by decide +kernel
theorem sourceP894L4579S1O0 : source (894,4579,1,0) = some P894L4579S1O0.box := by decide +kernel
theorem sourceP894L4579S2O0 : source (894,4579,2,0) = some P894L4579S2O0.box := by decide +kernel
theorem sourceP894L4842S0O0 : source (894,4842,0,0) = some P894L4842S0O0.box := by decide +kernel
theorem sourceP894L4842S1O0 : source (894,4842,1,0) = some P894L4842S1O0.box := by decide +kernel
theorem sourceP894L5017S0O0 : source (894,5017,0,0) = some P894L5017S0O0.box := by decide +kernel
theorem sourceP894L5017S1O0 : source (894,5017,1,0) = some P894L5017S1O0.box := by decide +kernel
theorem sourceP894L5017S2O0 : source (894,5017,2,0) = some P894L5017S2O0.box := by decide +kernel
theorem sourceP894L5017S3O0 : source (894,5017,3,0) = some P894L5017S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (894,3461,13,0) ∨ k = (894,3462,0,0) ∨ k = (894,3462,1,0) ∨ k = (894,3462,2,0) ∨ k = (894,4184,0,0) ∨ k = (894,4579,0,0) ∨ k = (894,4579,1,0) ∨ k = (894,4579,2,0) ∨ k = (894,4842,0,0) ∨ k = (894,4842,1,0) ∨ k = (894,5017,0,0) ∨ k = (894,5017,1,0) ∨ k = (894,5017,2,0) ∨ k = (894,5017,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0894.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P894L3461S13O0.box = b := Option.some.inj (sourceP894L3461S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L3461S13O0 p w inside
  · subst k
    have same : P894L3462S0O0.box = b := Option.some.inj (sourceP894L3462S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L3462S0O0 p w inside
  · subst k
    have same : P894L3462S1O0.box = b := Option.some.inj (sourceP894L3462S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L3462S1O0 p w inside
  · subst k
    have same : P894L3462S2O0.box = b := Option.some.inj (sourceP894L3462S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L3462S2O0 p w inside
  · subst k
    have same : P894L4184S0O0.box = b := Option.some.inj (sourceP894L4184S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4184S0O0 p w inside
  · subst k
    have same : P894L4579S0O0.box = b := Option.some.inj (sourceP894L4579S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4579S0O0 p w inside
  · subst k
    have same : P894L4579S1O0.box = b := Option.some.inj (sourceP894L4579S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4579S1O0 p w inside
  · subst k
    have same : P894L4579S2O0.box = b := Option.some.inj (sourceP894L4579S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4579S2O0 p w inside
  · subst k
    have same : P894L4842S0O0.box = b := Option.some.inj (sourceP894L4842S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4842S0O0 p w inside
  · subst k
    have same : P894L4842S1O0.box = b := Option.some.inj (sourceP894L4842S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L4842S1O0 p w inside
  · subst k
    have same : P894L5017S0O0.box = b := Option.some.inj (sourceP894L5017S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L5017S0O0 p w inside
  · subst k
    have same : P894L5017S1O0.box = b := Option.some.inj (sourceP894L5017S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L5017S1O0 p w inside
  · subst k
    have same : P894L5017S2O0.box = b := Option.some.inj (sourceP894L5017S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L5017S2O0 p w inside
  · subst k
    have same : P894L5017S3O0.box = b := Option.some.inj (sourceP894L5017S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0004.rowP894L5017S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0004
