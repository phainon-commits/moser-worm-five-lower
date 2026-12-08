import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P535L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,3,1,11,5,0] [12,0,0],.corner [1,72057594037927936,6,2,3,1,11,4,5,2,0,3,1,1,3,1,0,0] [0]],[0,1,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P535L62S0O0
namespace FifthStrict.CloudRoute.Crop.P535L62S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 535 62 3 0,.corner [1,72057594037927936,6,2,3,1,11,5,0,1,1,0] [0]],[0,1,-9,8534530260889800]⟩
def localLedger : Ledger := fun key => if key = (535,62,3,0) then some [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)] else (none)
end FifthStrict.CloudRoute.Crop.P535L62S3O0
namespace FifthStrict.CloudRoute.Crop.P535L62S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 535 62 4 0,.corner [1,72057594037927936,6,2,7,1,11,4,0,1,1,0] [0]],[0,1,-9,7595426696223578]⟩
def localLedger : Ledger := fun key => if key = (535,62,4,0) then some [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,7595426696223578)] else (none)
end FifthStrict.CloudRoute.Crop.P535L62S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0535Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P535L62S0O0.localLedger,P535L62S0O0.packet,P535L62S0O0.box),(P535L62S3O0.localLedger,P535L62S3O0.packet,P535L62S3O0.box),(P535L62S4O0.localLedger,P535L62S4O0.packet,P535L62S4O0.box)]
private theorem batchOK_Part0535Block0000 : CropRoute.batchPackets batchRows_Part0535Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P535L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0535Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0535Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P535L62S0O0
namespace FifthStrict.CloudRoute.Crop.P535L62S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0535Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0535Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P535L62S3O0
namespace FifthStrict.CloudRoute.Crop.P535L62S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0535Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0535Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P535L62S4O0
