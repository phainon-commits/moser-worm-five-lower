import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Refined021
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Parent 1001100101001011010 refined route 110111.
def box : PlacementBox := #v[⟨67794778456939221,68384298269608258⟩,⟨342658391113877575,343100530973379353⟩,⟨5305678314021330,6189958033024885⟩,⟨0,339962099171409⟩,⟨-7534522176590841,-7265432098855454⟩,⟨-1699810495857050,-1359848396685640⟩,⟨-8879972565267777,-8610882487532389⟩,⟨339962099171409,679924198342819⟩,⟨-1883630544147711,-1614540466412324⟩]
def fan : Leaf := [⟨72057594037927936,[2,7,1,11,4,12,0,6]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Refined021
