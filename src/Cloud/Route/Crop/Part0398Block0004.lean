import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P398L2588S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2588 2 0,.corner [1,72057594037927936,7,0,12,1,6,4,10,11,2,0,3,1,1,12,1,0,0] [0]],[0,1,-7,17034939089274820]⟩
def localLedger : Ledger := fun key => if key = (398,2588,2,0) then some [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17034939089274820),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2588S2O0
namespace FifthStrict.CloudRoute.Crop.P398L2588S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2588 3 0,.corner [1,72057594037927936,7,0,12,1,6,4,10,11,1,3,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0]],[0,1,-7,13694242384437305,2,-5,16266708579654498]⟩
def localLedger : Ledger := fun key => if key = (398,2588,3,0) then some [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,16266708579654498),(-5439393586742557,0),(8610882487532388,13694242384437305),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2588S3O0
namespace FifthStrict.CloudRoute.Crop.P398L2833S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,12,1,4,10,0] [0],.land 398 2833 0 0],[0,1,-7,4812496842068225]⟩
def localLedger : Ledger := fun key => if key = (398,2833,0,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4812496842068225,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2833S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(215764251436867428,219301370312881648),(-5439393586742557,0),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [2,39088815268066816,5,0,1,9,4,7,0,32968778769861120,5,0,8,1,4,7,0] [0],.corner [2,52018134451032576,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0,20039459586895360,8,11,0,2,12,1,9,4,10,2,0,5,1,1,0,1,2,3,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,8,11,0,2,12,1,9,4,10,0] [0],.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,2,1,-9,10763603109415485,-3,217532810874874538,-6,-16318180760227671,3,1,2,1,-9,10763603109415485,-3,217532810874874538,-6,-16318180760227671,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P398L3853S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 3853 1 0,.corner [2,52018134451032576,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0,20039459586895360,8,11,0,2,12,1,9,4,10,2,0,5,1,1,0,1,2,3,5,1,1,1,1,0,0,0] [0]],[0,1,-5,12598460390174714]⟩
def localLedger : Ledger := fun key => if key = (398,3853,1,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598460390174714),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3853S1O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 3853 2 0,.corner [2,52018134451032576,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0,20039459586895360,8,11,0,2,12,1,9,4,10,2,0,5,1,1,0,1,2,3,5,1,1,1,1,0,0,0] [0]],[0,1,-5,12598460390174714]⟩
def localLedger : Ledger := fun key => if key = (398,3853,2,0) then some [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598460390174714),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3853S2O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 3853 3 0,.corner [2,52018134451032576,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0,20039459586895360,8,11,0,2,12,1,9,4,10,2,0,5,1,1,0,1,2,3,5,1,1,1,1,0,0,0] [0]],[0,1,-5,12598542535831917]⟩
def localLedger : Ledger := fun key => if key = (398,3853,3,0) then some [(0,9432317002704587),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598542535831917),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3853S3O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,9687242798473936)]
def packet : CropRoute.Packet := ⟨#[.land 398 3860 0 0,.corner [1,72057594037927936,5,0,1,9,4,7,0] [0]],[0,1,-5,12713880803152786]⟩
def localLedger : Ledger := fun key => if key = (398,3860,0,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,12713880803152786),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,9687242798473936)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3860S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 3860 2 0,.corner [1,72057594037927936,5,0,1,9,4,7,0] [0]],[0,1,-5,12177109373645453]⟩
def localLedger : Ledger := fun key => if key = (398,3860,2,0) then some [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12177109373645453),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3860S2O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 3860 4 0,.corner [1,72057594037927936,8,0,2,1,9,6,4,10,11,2,1,5,1,1,1,1,0,0] [0]],[0,1,-7,14417181813901028]⟩
def localLedger : Ledger := fun key => if key = (398,3860,4,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,14417181813901028),(-2719696793371279,0),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L3860S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0398Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P398L2588S2O0.localLedger,P398L2588S2O0.packet,P398L2588S2O0.box),(P398L2588S3O0.localLedger,P398L2588S3O0.packet,P398L2588S3O0.box),(P398L2833S0O0.localLedger,P398L2833S0O0.packet,P398L2833S0O0.box),(P398L3853S0O0.localLedger,P398L3853S0O0.packet,P398L3853S0O0.box),(P398L3853S1O0.localLedger,P398L3853S1O0.packet,P398L3853S1O0.box),(P398L3853S2O0.localLedger,P398L3853S2O0.packet,P398L3853S2O0.box),(P398L3853S3O0.localLedger,P398L3853S3O0.packet,P398L3853S3O0.box),(P398L3860S0O0.localLedger,P398L3860S0O0.packet,P398L3860S0O0.box),(P398L3860S2O0.localLedger,P398L3860S2O0.packet,P398L3860S2O0.box),(P398L3860S4O0.localLedger,P398L3860S4O0.packet,P398L3860S4O0.box)]
private theorem batchOK_Part0398Block0004 : CropRoute.batchPackets batchRows_Part0398Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P398L2588S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2588S2O0
namespace FifthStrict.CloudRoute.Crop.P398L2588S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2588S3O0
namespace FifthStrict.CloudRoute.Crop.P398L2833S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2833S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3853S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3853S1O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3853S2O0
namespace FifthStrict.CloudRoute.Crop.P398L3853S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3853S3O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3860S0O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3860S2O0
namespace FifthStrict.CloudRoute.Crop.P398L3860S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L3860S4O0
