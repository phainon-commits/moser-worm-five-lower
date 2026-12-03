import HistoricalFanTree
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate FifthStrict FifthStrict.HistoricalFan
namespace Prior2483Leaf039
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Source route 10011001110010100000100.
def box : PlacementBox := #v[⟨67205258644270184,68384298269608258⟩,⟨341331971535372243,342216251254375798⟩,⟨5305678314021330,6189958033024885⟩,⟨679924198342819,1019886297514229⟩,⟨-7534522176590841,-7265432098855454⟩,⟨-2039772595028460,-1699810495857050⟩,⟨-8879972565267777,-8610882487532389⟩,⟨0,339962099171409⟩,⟨-2152720621883098,-1883630544147711⟩]
def fan : Leaf := [⟨41961008264812032,[6,2,7,10,1,5,12,0]⟩,⟨30096585773115904,[2,7,1,11,4,12,0,9,6]⟩]
theorem accepted : aboveScreen box fan = true := by decide +kernel
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : box.Mem (placementCoordinates p)) : U4 < normArea5 p w := at_leaf box fan accepted p w h
#print axioms strict_five
end Prior2483Leaf039
