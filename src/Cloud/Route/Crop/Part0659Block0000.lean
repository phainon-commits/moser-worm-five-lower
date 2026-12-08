import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P659L632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,1,9,10,11,2,1,5,1,1,12,1,0,0] [10,2,0,9,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P659L632S0O0
namespace FifthStrict.CloudRoute.Crop.P659L662S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,1,9,10,11,2,1,5,1,1,12,1,0,0] [10,2,0,9,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P659L662S0O0
namespace FifthStrict.CloudRoute.Crop.P659L937S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,50947305841468672,5,0,2,1,9,10,0,2412502997103872,4,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.land 659 937 1 0],[0,1,-5,-7494850147617319]⟩
def localLedger : Ledger := fun key => if key = (659,937,1,0) then some [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-7494850147617319,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L937S1O0
namespace FifthStrict.CloudRoute.Crop.P659L937S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,50947305841468672,5,0,2,1,9,10,0,2412502997103872,4,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.land 659 937 2 0,.corner [1,72057594037927936,7,0,2,1,9,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-1408958709470233,-5,-8374021249594376]⟩
def localLedger : Ledger := fun key => if key = (659,937,2,0) then some [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8374021249594376,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1408958709470233),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L937S2O0
namespace FifthStrict.CloudRoute.Crop.P659L937S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,50947305841468672,5,0,2,1,9,10,0,2412502997103872,4,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.land 659 937 3 0,.corner [1,72057594037927936,7,0,2,1,9,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-1408960150622114,-5,-8374703635009915]⟩
def localLedger : Ledger := fun key => if key = (659,937,3,0) then some [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8374703635009915,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1408960150622114),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L937S3O0
namespace FifthStrict.CloudRoute.Crop.P659L939S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,1359848396685639),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 659 939 0 0,.corner [1,72057594037927936,6,0,2,12,1,8,5,0] [0]],[0,1,-7,-179883136604402]⟩
def localLedger : Ledger := fun key => if key = (659,939,0,0) then some [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-179883136604402),(0,1359848396685639),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L939S0O0
namespace FifthStrict.CloudRoute.Crop.P659L939S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 659 939 1 0,.corner [2,39190316824918784,5,0,2,12,1,4,0,32867277213009152,5,0,2,1,9,4,0] [0]],[0,1,-5,-171258563174002]⟩
def localLedger : Ledger := fun key => if key = (659,939,1,0) then some [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-171258563174002),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L939S1O0
namespace FifthStrict.CloudRoute.Crop.P659L976S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 659 976 4 0,.corner [1,72057594037927936,8,0,2,12,1,9,8,5,10,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,-196867832095082]⟩
def localLedger : Ledger := fun key => if key = (659,976,4,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-196867832095082),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L976S4O0
namespace FifthStrict.CloudRoute.Crop.P659L976S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,1,9,10,0] [0],.land 659 976 5 0],[0,1,-7,-8020628470578225]⟩
def localLedger : Ledger := fun key => if key = (659,976,5,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8020628470578225,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P659L976S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0659Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P659L632S0O0.localLedger,P659L632S0O0.packet,P659L632S0O0.box),(P659L662S0O0.localLedger,P659L662S0O0.packet,P659L662S0O0.box),(P659L937S1O0.localLedger,P659L937S1O0.packet,P659L937S1O0.box),(P659L937S2O0.localLedger,P659L937S2O0.packet,P659L937S2O0.box),(P659L937S3O0.localLedger,P659L937S3O0.packet,P659L937S3O0.box),(P659L939S0O0.localLedger,P659L939S0O0.packet,P659L939S0O0.box),(P659L939S1O0.localLedger,P659L939S1O0.packet,P659L939S1O0.box),(P659L976S4O0.localLedger,P659L976S4O0.packet,P659L976S4O0.box),(P659L976S5O0.localLedger,P659L976S5O0.packet,P659L976S5O0.box)]
private theorem batchOK_Part0659Block0000 : CropRoute.batchPackets batchRows_Part0659Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P659L632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L632S0O0
namespace FifthStrict.CloudRoute.Crop.P659L662S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L662S0O0
namespace FifthStrict.CloudRoute.Crop.P659L937S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L937S1O0
namespace FifthStrict.CloudRoute.Crop.P659L937S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L937S2O0
namespace FifthStrict.CloudRoute.Crop.P659L937S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L937S3O0
namespace FifthStrict.CloudRoute.Crop.P659L939S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L939S0O0
namespace FifthStrict.CloudRoute.Crop.P659L939S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L939S1O0
namespace FifthStrict.CloudRoute.Crop.P659L976S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L976S4O0
namespace FifthStrict.CloudRoute.Crop.P659L976S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0659Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0659Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P659L976S5O0
