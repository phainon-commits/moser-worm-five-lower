import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Refined018
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Parent 1001100101001011010 refined route 110011.
def box : PlacementBox := #v[⟨67794778456939221,68384298269608258⟩,⟨342658391113877575,343100530973379353⟩,⟨5305678314021330,6189958033024885⟩,⟨0,339962099171409⟩,⟨-7534522176590841,-7265432098855454⟩,⟨-1699810495857050,-1359848396685640⟩,⟨-8879972565267777,-8610882487532389⟩,⟨339962099171409,679924198342819⟩,⟨-2152720621883098,-1883630544147711⟩]
def fan : Leaf := [⟨54900733745846784,[4,0,6,2,7,1]⟩,⟨7746318251243776,[4,0,9,6,2,7,1]⟩,⟨2404871602794496,[6,2,7,10,1,11,5,12,0]⟩,⟨5685258377962240,[6,2,7,10,1,5,12,0]⟩,⟨1320412060080640,[2,7,1,11,4,12,0,6]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Refined018
