import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Refined005
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Parent 10011000 refined route 10.
def box : PlacementBox := #v[⟨66026219018932111,68384298269608258⟩,⟨341331971535372243,343100530973379353⟩,⟨3537118876014220,5305678314021330⟩,⟨679924198342819,1359848396685639⟩,⟨-7534522176590841,-6458161865649292⟩,⟨-2719696793371279,-2039772595028460⟩,⟨-9687242798473938,-8610882487532389⟩,⟨0,1359848396685639⟩,⟨-2152720621883098,-1076360310941549⟩]
def fan : Leaf := [⟨72057594037927936,[6,2,7,10,1,4,12,0]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Refined005
