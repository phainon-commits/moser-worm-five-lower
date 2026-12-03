import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Leaf003
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Source route 100011.
def box : PlacementBox := #v[⟨66026219018932111,68384298269608258⟩,⟨341331971535372243,343100530973379353⟩,⟨3537118876014220,7074237752028440⟩,⟨0,1359848396685639⟩,⟨-7534522176590841,-6458161865649292⟩,⟨-2719696793371279,-1359848396685640⟩,⟨-9687242798473938,-8610882487532389⟩,⟨1359848396685639,2719696793371278⟩,⟨-4305441243766195,-2152720621883098⟩]
def fan : Leaf := [⟨72057594037927936,[0,6,2,7,10,1,4]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Leaf003
