import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P643L5006S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.land 643 5006 2 0,.corner [1,72057594037927936,9,0,6,2,1,9,8,5,4,11,2,0,4,1,1,6,1,0,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,-484380514610176]⟩
def localLedger : Ledger := fun key => if key = (643,5006,2,0) then some [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-2152720621883098,-484380514610176),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P643L5006S2O0
namespace FifthStrict.CloudRoute.Crop.P643L5037S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64257659580925000),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-17678029156913310,-17338067057741901),(-1076360310941549,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,11,0,2,7,1,9,5,10,4,1,1,0] [0],.corner [1,72057594037927936,6,2,1,3,10,11,0,0] [0],.corner [1,72057594037927936,10,0,6,2,7,1,8,5,10,4,11,1,9,0] [0],.corner [1,72057594037927936,8,0,2,1,8,5,10,4,11,0] [0],.corner [4,11794054319007744,8,11,0,2,1,9,8,5,4,0,16641920752884736,6,2,1,3,10,11,0,0,39838207639632896,6,2,1,9,3,4,0,0,3783411326402560,7,11,0,2,1,9,5,4,0] [0]],[0,1,2,3,-7,-1076360310941549,1,-4,-17508048107327606,-8,-4759469388399738,4,-3,221069929750888758,-2,334257733783343802]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P643L5037S0O0
namespace FifthStrict.CloudRoute.Crop.P643L5049S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,2,7,1,9,4,10,11,2,0,4,1,1,6,1,0,2,1,4,1,1,4,1,0,0] [0],.land 643 5049 2 0],[0,1,-7,-3917847768891823]⟩
def localLedger : Ledger := fun key => if key = (643,5049,2,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3917847768891823,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P643L5049S2O0
namespace FifthStrict.CloudRoute.Crop.P643L5106S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,9,10,4,0] [0],.land 643 5106 4 0],[0,1,-7,-4273995309728043]⟩
def localLedger : Ledger := fun key => if key = (643,5106,4,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4273995309728043,0),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P643L5106S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0643Block0015 : List (Ledger × CropRoute.Packet × Box) := [(P643L5006S2O0.localLedger,P643L5006S2O0.packet,P643L5006S2O0.box),(P643L5037S0O0.localLedger,P643L5037S0O0.packet,P643L5037S0O0.box),(P643L5049S2O0.localLedger,P643L5049S2O0.packet,P643L5049S2O0.box),(P643L5106S4O0.localLedger,P643L5106S4O0.packet,P643L5106S4O0.box)]
private theorem batchOK_Part0643Block0015 : CropRoute.batchPackets batchRows_Part0643Block0015 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P643L5006S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0015 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0015 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L5006S2O0
namespace FifthStrict.CloudRoute.Crop.P643L5037S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0015 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0015 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L5037S0O0
namespace FifthStrict.CloudRoute.Crop.P643L5049S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0015 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0015 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L5049S2O0
namespace FifthStrict.CloudRoute.Crop.P643L5106S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0015 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0015 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L5106S4O0
