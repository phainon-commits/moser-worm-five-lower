import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P286L66S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 66 2 0,.corner [1,72057594037927936,7,2,8,5,1,11,4,0,2,2,5,1,1,1,1,0,0] [0]],[0,1,-5,8468360492860712]⟩
def localLedger : Ledger := fun key => if key = (286,66,2,0) then some [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P286L66S2O0
namespace FifthStrict.CloudRoute.Crop.P286L331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 331 0 0,.corner [1,72057594037927936,7,0,2,8,1,11,4,7,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,6288082164713749]⟩
def localLedger : Ledger := fun key => if key = (286,331,0,0) then some [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(3229080932824645,4305441243766194),(0,10878787173485113),(0,6288082164713749)] else (none)
end FifthStrict.CloudRoute.Crop.P286L331S0O0
namespace FifthStrict.CloudRoute.Crop.P286L331S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,1,11,4,7,2,1,4,1,1,1,1,0,0] [0],.land 286 331 1 0,.corner [1,72057594037927936,6,0,8,1,11,4,7,1,1,0] [0]],[0,1,2,-9,7426541710197184,-6,-21516855866023363]⟩
def localLedger : Ledger := fun key => if key = (286,331,1,0) then some [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-21516855866023363,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,7426541710197184)] else (none)
end FifthStrict.CloudRoute.Crop.P286L331S1O0
namespace FifthStrict.CloudRoute.Crop.P286L582S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 582 0 0,.corner [1,72057594037927936,8,0,8,2,3,1,11,4,12,2,0,4,1,1,8,1,0,0] [0]],[0,1,-9,6873217930763399]⟩
def localLedger : Ledger := fun key => if key = (286,582,0,0) then some [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,6873217930763399)] else (none)
end FifthStrict.CloudRoute.Crop.P286L582S0O0
namespace FifthStrict.CloudRoute.Crop.P286L743S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 743 0 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-9,2770400479704037,1,-8,5377797314207056]⟩
def localLedger : Ledger := fun key => if key = (286,743,0,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377797314207056),(0,2770400479704037)] else (none)
end FifthStrict.CloudRoute.Crop.P286L743S0O0
namespace FifthStrict.CloudRoute.Crop.P286L743S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 743 1 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-9,2708508771032980,1,-8,5377782182112308]⟩
def localLedger : Ledger := fun key => if key = (286,743,1,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377782182112308),(0,2708508771032980)] else (none)
end FifthStrict.CloudRoute.Crop.P286L743S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1050S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 1050 0 0,.corner [1,72057594037927936,7,0,2,8,1,11,4,7,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,6139820062101011]⟩
def localLedger : Ledger := fun key => if key = (286,1050,0,0) then some [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,10878787173485113),(0,6139820062101011)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1050S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1117S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 1117 0 0,.corner [1,72057594037927936,6,0,8,1,11,4,7,1,1,0] [0]],[0,1,-9,7191775907093794]⟩
def localLedger : Ledger := fun key => if key = (286,1117,0,0) then some [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1117S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1117S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 286 1117 1 0,.corner [1,72057594037927936,6,0,8,1,11,4,7,1,1,0] [0]],[0,1,-9,7996866037792338]⟩
def localLedger : Ledger := fun key => if key = (286,1117,1,0) then some [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,7996866037792338)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1117S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 1223 0 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,1,4,0] [0]],[0,1,-9,3070236451951497,2,-8,4782688056566616]⟩
def localLedger : Ledger := fun key => if key = (286,1223,0,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,4782688056566616),(0,3070236451951497)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1223S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 1223 1 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,1,4,0] [0]],[0,1,-9,3389236141333345,2,-8,5376521894792584]⟩
def localLedger : Ledger := fun key => if key = (286,1223,1,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5376521894792584),(0,3389236141333345)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1223S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 1223 2 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,1,4,0] [0]],[0,1,-9,3329229459322320,2,-8,5380082981089939]⟩
def localLedger : Ledger := fun key => if key = (286,1223,2,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5380082981089939),(0,3329229459322320)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1223S2O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,11,4,12,1,4,0] [0],.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.corner [1,72057594037927936,6,0,8,1,11,4,12,1,1,0] [0],.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-3,3537118876014220,2,3,-3,3537118876014220,-2,130873398412526144]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P286L1223S4O0
namespace FifthStrict.CloudRoute.Crop.P286L1598S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(8072702332061613,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 286 1598 0 0,.corner [1,72057594037927936,6,0,2,1,11,4,7,0] [0]],[0,1,-9,2414675916944819]⟩
def localLedger : Ledger := fun key => if key = (286,1598,0,0) then some [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(8072702332061613,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2414675916944819)] else (none)
end FifthStrict.CloudRoute.Crop.P286L1598S0O0
namespace FifthStrict.CloudRoute.Crop.P286L2373S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,1,6,4,0] [0],.land 286 2373 1 0],[0,1,-4,-21335895468388094]⟩
def localLedger : Ledger := fun key => if key = (286,2373,1,0) then some [(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P286L2373S1O0
namespace FifthStrict.CloudRoute.Crop.P286L2376S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(0,28296951008113761),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,65516499592345856,5,0,1,6,4,7,0,4524625230465024,4,0,2,1,4,0,1436316682361088,5,0,1,11,6,4,0,580152532755968,5,0,9,1,6,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P286L2376S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0286Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P286L66S2O0.localLedger,P286L66S2O0.packet,P286L66S2O0.box),(P286L331S0O0.localLedger,P286L331S0O0.packet,P286L331S0O0.box),(P286L331S1O0.localLedger,P286L331S1O0.packet,P286L331S1O0.box),(P286L582S0O0.localLedger,P286L582S0O0.packet,P286L582S0O0.box),(P286L743S0O0.localLedger,P286L743S0O0.packet,P286L743S0O0.box),(P286L743S1O0.localLedger,P286L743S1O0.packet,P286L743S1O0.box),(P286L1050S0O0.localLedger,P286L1050S0O0.packet,P286L1050S0O0.box),(P286L1117S0O0.localLedger,P286L1117S0O0.packet,P286L1117S0O0.box),(P286L1117S1O0.localLedger,P286L1117S1O0.packet,P286L1117S1O0.box),(P286L1223S0O0.localLedger,P286L1223S0O0.packet,P286L1223S0O0.box),(P286L1223S1O0.localLedger,P286L1223S1O0.packet,P286L1223S1O0.box),(P286L1223S2O0.localLedger,P286L1223S2O0.packet,P286L1223S2O0.box),(P286L1223S4O0.localLedger,P286L1223S4O0.packet,P286L1223S4O0.box),(P286L1598S0O0.localLedger,P286L1598S0O0.packet,P286L1598S0O0.box),(P286L2373S1O0.localLedger,P286L2373S1O0.packet,P286L2373S1O0.box),(P286L2376S1O0.localLedger,P286L2376S1O0.packet,P286L2376S1O0.box)]
private theorem batchOK_Part0286Block0000 : CropRoute.batchPackets batchRows_Part0286Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P286L66S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L66S2O0
namespace FifthStrict.CloudRoute.Crop.P286L331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L331S0O0
namespace FifthStrict.CloudRoute.Crop.P286L331S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L331S1O0
namespace FifthStrict.CloudRoute.Crop.P286L582S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L582S0O0
namespace FifthStrict.CloudRoute.Crop.P286L743S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L743S0O0
namespace FifthStrict.CloudRoute.Crop.P286L743S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L743S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1050S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1050S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1117S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1117S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1117S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1117S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1223S0O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1223S1O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1223S2O0
namespace FifthStrict.CloudRoute.Crop.P286L1223S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1223S4O0
namespace FifthStrict.CloudRoute.Crop.P286L1598S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L1598S0O0
namespace FifthStrict.CloudRoute.Crop.P286L2373S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L2373S1O0
namespace FifthStrict.CloudRoute.Crop.P286L2376S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0286Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0286Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P286L2376S1O0
