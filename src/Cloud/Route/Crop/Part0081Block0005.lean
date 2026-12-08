import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P81L272S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,7,1,5,0] [0],.land 81 272 7 0,.corner [4,29736317052973312,5,0,2,1,3,4,0,5357082643258112,4,0,2,1,4,0,18088635913970944,5,0,8,5,1,7,0,18875558427725568,5,0,8,2,1,7,0] [5,0,8,1,0,0,0]],[0,1,2,-7,-6659449710562660,-5,-8490681773765841]⟩
def localLedger : Ledger := fun key => if key = (81,272,7,0) then some [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8490681773765841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6659449710562660),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L272S7O0
namespace FifthStrict.CloudRoute.Crop.P81L272S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 81 272 8 0,.corner [4,29736317052973312,5,0,2,1,3,4,0,5357082643258112,4,0,2,1,4,0,18088635913970944,5,0,8,5,1,7,0,18875558427725568,5,0,8,2,1,7,0] [0]],[0,1,-7,-4551017847703094]⟩
def localLedger : Ledger := fun key => if key = (81,272,8,0) then some [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4551017847703094),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L272S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0081Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P81L272S7O0.localLedger,P81L272S7O0.packet,P81L272S7O0.box),(P81L272S8O0.localLedger,P81L272S8O0.packet,P81L272S8O0.box)]
private theorem batchOK_Part0081Block0005 : CropRoute.batchPackets batchRows_Part0081Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P81L272S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L272S7O0
namespace FifthStrict.CloudRoute.Crop.P81L272S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L272S8O0
