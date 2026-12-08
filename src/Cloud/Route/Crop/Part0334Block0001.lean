import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P334L525S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,8,5,1,11,4,12,0,2,0,4,1,1,8,1,0,0] [0],.land 334 525 11 0],[0,1,-7,4503304911810880]⟩
def localLedger : Ledger := fun key => if key = (334,525,11,0) then some [(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4503304911810880,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L525S11O0
namespace FifthStrict.CloudRoute.Crop.P334L545S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,3,1,4,12,0] [0],.land 334 545 3 0,.corner [1,72057594037927936,5,0,8,1,4,12,0] [0]],[0,1,-7,4542764370881990,2,-5,4987205522844765]⟩
def localLedger : Ledger := fun key => if key = (334,545,3,0) then some [(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L545S3O0
namespace FifthStrict.CloudRoute.Crop.P334L545S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,4,12,1,1,0] [0],.land 334 545 8 0],[0,1,-7,4520686644644709]⟩
def localLedger : Ledger := fun key => if key = (334,545,8,0) then some [(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4520686644644709,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L545S8O0
namespace FifthStrict.CloudRoute.Crop.P334L593S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 334 593 0 0,.corner [1,72057594037927936,8,9,0,8,5,1,11,4,12,2,2,6,1,1,5,1,0,0] [0]],[0,1,-5,6865904084968549]⟩
def localLedger : Ledger := fun key => if key = (334,593,0,0) then some [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6865904084968549),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P334L593S0O0
namespace FifthStrict.CloudRoute.Crop.P334L632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 632 0 0,.corner [1,72057594037927936,7,0,8,2,1,11,4,12,2,0,3,1,1,8,1,0,0] [0]],[0,1,-9,4195320666829612]⟩
def localLedger : Ledger := fun key => if key = (334,632,0,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4195320666829612)] else (none)
end FifthStrict.CloudRoute.Crop.P334L632S0O0
namespace FifthStrict.CloudRoute.Crop.P334L632S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 632 1 0,.corner [1,72057594037927936,6,0,2,1,11,4,12,0] [0]],[0,1,-9,4073279602111335]⟩
def localLedger : Ledger := fun key => if key = (334,632,1,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4073279602111335)] else (none)
end FifthStrict.CloudRoute.Crop.P334L632S1O0
namespace FifthStrict.CloudRoute.Crop.P334L712S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,2,5,1,1,10,1,0,0] [0],.land 334 712 0 0,.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,-9,134662672889960,2,-4,3995437944999983]⟩
def localLedger : Ledger := fun key => if key = (334,712,0,0) then some [(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,3995437944999983),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(134662672889960,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L712S0O0
namespace FifthStrict.CloudRoute.Crop.P334L712S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 712 1 0,.corner [3,50631703441105920,5,8,5,1,4,0,0,2135315796204032,6,8,5,1,4,7,0,0,19290574800617984,4,0,2,1,4,0] [0]],[0,1,-4,3582904616253143]⟩
def localLedger : Ledger := fun key => if key = (334,712,1,0) then some [(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582904616253143),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L712S1O0
namespace FifthStrict.CloudRoute.Crop.P334L712S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 712 2 0,.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,-4,3995529458144411]⟩
def localLedger : Ledger := fun key => if key = (334,712,2,0) then some [(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,3995529458144411),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L712S2O0
namespace FifthStrict.CloudRoute.Crop.P334L712S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 712 3 0,.corner [3,50631703441105920,5,8,5,1,4,0,0,2135315796204032,6,8,5,1,4,7,0,0,19290574800617984,4,0,2,1,4,0] [0]],[0,1,-4,3582933439290758]⟩
def localLedger : Ledger := fun key => if key = (334,712,3,0) then some [(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582933439290758),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L712S3O0
namespace FifthStrict.CloudRoute.Crop.P334L718S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,2,5,1,1,10,1,0,0] [0],.land 334 718 0 0,.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,-9,841415805004944,2,-4,3102488710466934]⟩
def localLedger : Ledger := fun key => if key = (334,718,0,0) then some [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,3102488710466934),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(841415805004944,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L718S0O0
namespace FifthStrict.CloudRoute.Crop.P334L718S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,10,1,4,7,12,2,2,6,1,1,10,1,0,0] [0],.land 334 718 1 0,.corner [1,72057594037927936,7,0,8,10,1,4,7,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-9,561620490811312,2,-4,3102606884921156]⟩
def localLedger : Ledger := fun key => if key = (334,718,1,0) then some [(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,3102606884921156),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(561620490811312,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L718S1O0
namespace FifthStrict.CloudRoute.Crop.P334L718S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 718 3 0,.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,-4,5010525522003260]⟩
def localLedger : Ledger := fun key => if key = (334,718,3,0) then some [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5010525522003260),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L718S3O0
namespace FifthStrict.CloudRoute.Crop.P334L766S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,5305678314021330),(0,339962099171409),(7265432098855452,7534522176590839),(-3059658892542689,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,4,7,1,4,0] [0],.land 334 766 0 0],[0,1,-9,1321461334757798]⟩
def localLedger : Ledger := fun key => if key = (334,766,0,0) then some [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,5305678314021330),(0,339962099171409),(7265432098855452,7534522176590839),(-3059658892542689,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(1321461334757798,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L766S0O0
namespace FifthStrict.CloudRoute.Crop.P334L887S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 334 887 3 0],[0,1,-9,45353770263412]⟩
def localLedger : Ledger := fun key => if key = (334,887,3,0) then some [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(45353770263412,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L887S3O0
namespace FifthStrict.CloudRoute.Crop.P334L1064S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,11,4,7,0] [0],.land 334 1064 0 0],[0,1,-9,150157937911876]⟩
def localLedger : Ledger := fun key => if key = (334,1064,0,0) then some [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9149062643003162,9687242798473936),(-2719696793371279,0),(150157937911876,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L1064S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0334Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P334L525S11O0.localLedger,P334L525S11O0.packet,P334L525S11O0.box),(P334L545S3O0.localLedger,P334L545S3O0.packet,P334L545S3O0.box),(P334L545S8O0.localLedger,P334L545S8O0.packet,P334L545S8O0.box),(P334L593S0O0.localLedger,P334L593S0O0.packet,P334L593S0O0.box),(P334L632S0O0.localLedger,P334L632S0O0.packet,P334L632S0O0.box),(P334L632S1O0.localLedger,P334L632S1O0.packet,P334L632S1O0.box),(P334L712S0O0.localLedger,P334L712S0O0.packet,P334L712S0O0.box),(P334L712S1O0.localLedger,P334L712S1O0.packet,P334L712S1O0.box),(P334L712S2O0.localLedger,P334L712S2O0.packet,P334L712S2O0.box),(P334L712S3O0.localLedger,P334L712S3O0.packet,P334L712S3O0.box),(P334L718S0O0.localLedger,P334L718S0O0.packet,P334L718S0O0.box),(P334L718S1O0.localLedger,P334L718S1O0.packet,P334L718S1O0.box),(P334L718S3O0.localLedger,P334L718S3O0.packet,P334L718S3O0.box),(P334L766S0O0.localLedger,P334L766S0O0.packet,P334L766S0O0.box),(P334L887S3O0.localLedger,P334L887S3O0.packet,P334L887S3O0.box),(P334L1064S0O0.localLedger,P334L1064S0O0.packet,P334L1064S0O0.box)]
private theorem batchOK_Part0334Block0001 : CropRoute.batchPackets batchRows_Part0334Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P334L525S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L525S11O0
namespace FifthStrict.CloudRoute.Crop.P334L545S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L545S3O0
namespace FifthStrict.CloudRoute.Crop.P334L545S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L545S8O0
namespace FifthStrict.CloudRoute.Crop.P334L593S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L593S0O0
namespace FifthStrict.CloudRoute.Crop.P334L632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L632S0O0
namespace FifthStrict.CloudRoute.Crop.P334L632S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L632S1O0
namespace FifthStrict.CloudRoute.Crop.P334L712S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L712S0O0
namespace FifthStrict.CloudRoute.Crop.P334L712S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L712S1O0
namespace FifthStrict.CloudRoute.Crop.P334L712S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L712S2O0
namespace FifthStrict.CloudRoute.Crop.P334L712S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L712S3O0
namespace FifthStrict.CloudRoute.Crop.P334L718S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L718S0O0
namespace FifthStrict.CloudRoute.Crop.P334L718S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L718S1O0
namespace FifthStrict.CloudRoute.Crop.P334L718S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L718S3O0
namespace FifthStrict.CloudRoute.Crop.P334L766S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L766S0O0
namespace FifthStrict.CloudRoute.Crop.P334L887S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L887S3O0
namespace FifthStrict.CloudRoute.Crop.P334L1064S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1064S0O0
