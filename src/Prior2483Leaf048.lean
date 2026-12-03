import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Leaf048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Source route 1001100111001010010011.
def box : PlacementBox := #v[⟨67205258644270184,68384298269608258⟩,⟨341331971535372243,342216251254375798⟩,⟨5305678314021330,6189958033024885⟩,⟨1019886297514229,1359848396685639⟩,⟨-7265432098855454,-6996342021120067⟩,⟨-2039772595028460,-1699810495857050⟩,⟨-8879972565267777,-8610882487532389⟩,⟨0,339962099171409⟩,⟨-2152720621883098,-1614540466412324⟩]
def fan : Leaf := [⟨72057594037927936,[4,0,6,2,7,1]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Leaf048
