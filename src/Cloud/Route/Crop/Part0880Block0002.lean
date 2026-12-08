import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L1128S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,11447275561880320,7,0,2,10,11,1,8,5,0,60610318476047616,7,4,0,9,2,10,11,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L1128S6O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,11,1,8,5,0] [0],.land 880 1129 2 0],[0,1,0,-7,-5018483562688808,-5,-8382432532546423]⟩
def localLedger : Ledger := fun key => if key = (880,1129,2,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8382432532546423,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5018483562688808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1129S2O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,11,1,8,5,0] [0],.land 880 1129 3 0],[0,1,0,-7,-4815480747037336,-5,-8382432532546423]⟩
def localLedger : Ledger := fun key => if key = (880,1129,3,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8382432532546423,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4815480747037336),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1129S3O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,10761569453678592,7,0,2,10,11,1,8,5,0,54863183853525504,7,4,0,9,2,10,11,1,0,6432840730723840,6,0,2,10,11,1,4,0] [0],.corner [2,55060388619099136,7,4,0,9,2,10,11,1,0,16997205418828800,6,0,2,10,11,1,4,0] [0],.land 880 1129 4 0],[0,1,1,2,-9,-6063779124264666,1,-8,4949156230888978,1,-7,-7438166041267382,-6,836255040119947,-5,-6726855266329500]⟩
def localLedger : Ledger := fun key => if key = (880,1129,4,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-6726855266329500,-6458161865649292),(836255040119947,2719696793371278),(-8610882487532389,-7438166041267382),(2719696793371278,4949156230888978),(-6063779124264666,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1129S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,10766685483609600,7,0,2,10,11,1,8,5,0,54906063029304576,7,4,0,9,2,10,11,1,0,6384845525013760,6,0,2,10,11,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L1129S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1279 3 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,6,0] [0]],[0,1,-7,-5045496513541746]⟩
def localLedger : Ledger := fun key => if key = (880,1279,3,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5045496513541746),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1279S3O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1279 4 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,6,0] [0]],[0,1,-7,-5091653725978681]⟩
def localLedger : Ledger := fun key => if key = (880,1279,4,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5091653725978681),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1279S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,6,0] [0],.land 880 1279 5 0,.corner [1,72057594037927936,7,4,0,9,2,10,11,1,0] [0]],[0,1,2,-7,-5278794503454584,-5,-7866714890865092]⟩
def localLedger : Ledger := fun key => if key = (880,1279,5,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-7866714890865092,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5278794503454584),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1279S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1989 4 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,6,0] [0]],[0,1,-7,-4797859062415361]⟩
def localLedger : Ledger := fun key => if key = (880,1989,4,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4797859062415361),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1989S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1989 5 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,7,0] [0]],[0,1,-7,-5010079485496164]⟩
def localLedger : Ledger := fun key => if key = (880,1989,5,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5010079485496164),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1989S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1989 6 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,6,0] [0]],[0,1,-7,-4329703756254704]⟩
def localLedger : Ledger := fun key => if key = (880,1989,6,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4329703756254704),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1989S6O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 1989 7 0,.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,7,0] [0]],[0,1,-7,-4456948820414401]⟩
def localLedger : Ledger := fun key => if key = (880,1989,7,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4456948820414401),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L1989S7O0
namespace FifthStrict.CloudRoute.Crop.P880L2283S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 880 2283 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,8,5,1,3,0] [0]],[0,1,-7,-4414024832221947]⟩
def localLedger : Ledger := fun key => if key = (880,2283,3,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4414024832221947),(0,1359848396685639),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L2283S3O0
namespace FifthStrict.CloudRoute.Crop.P880L5164S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,1,5,0] [0],.land 880 5164 1 0],[0,1,-5,-10738182631390786]⟩
def localLedger : Ledger := fun key => if key = (880,5164,1,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10738182631390786,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L5164S1O0
namespace FifthStrict.CloudRoute.Crop.P880L5172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-5650891632443131,-5381801554707744)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,7,1,0] [0],.land 880 5172 0 0],[0,1,-5,-10726071911560831]⟩
def localLedger : Ledger := fun key => if key = (880,5172,0,0) then some [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10726071911560831,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-5650891632443131,-5381801554707744)] else (none)
end FifthStrict.CloudRoute.Crop.P880L5172S0O0
namespace FifthStrict.CloudRoute.Crop.P880L5745S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-12378143575827809,-11839963420357035),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.corner [1,72057594037927936,6,0,9,6,2,7,1,0] [0],.land 880 5745 0 0],[0,1,2,-7,-12759013356602502,-5,-12344291638724731]⟩
def localLedger : Ledger := fun key => if key = (880,5745,0,0) then some [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-12344291638724731,-11839963420357035),(5439393586742556,8159090380113834),(-12759013356602502,-10763603109415486),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L5745S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P880L1128S6O0.localLedger,P880L1128S6O0.packet,P880L1128S6O0.box),(P880L1129S2O0.localLedger,P880L1129S2O0.packet,P880L1129S2O0.box),(P880L1129S3O0.localLedger,P880L1129S3O0.packet,P880L1129S3O0.box),(P880L1129S4O0.localLedger,P880L1129S4O0.packet,P880L1129S4O0.box),(P880L1129S5O0.localLedger,P880L1129S5O0.packet,P880L1129S5O0.box),(P880L1279S3O0.localLedger,P880L1279S3O0.packet,P880L1279S3O0.box),(P880L1279S4O0.localLedger,P880L1279S4O0.packet,P880L1279S4O0.box),(P880L1279S5O0.localLedger,P880L1279S5O0.packet,P880L1279S5O0.box),(P880L1989S4O0.localLedger,P880L1989S4O0.packet,P880L1989S4O0.box),(P880L1989S5O0.localLedger,P880L1989S5O0.packet,P880L1989S5O0.box),(P880L1989S6O0.localLedger,P880L1989S6O0.packet,P880L1989S6O0.box),(P880L1989S7O0.localLedger,P880L1989S7O0.packet,P880L1989S7O0.box),(P880L2283S3O0.localLedger,P880L2283S3O0.packet,P880L2283S3O0.box),(P880L5164S1O0.localLedger,P880L5164S1O0.packet,P880L5164S1O0.box),(P880L5172S0O0.localLedger,P880L5172S0O0.packet,P880L5172S0O0.box),(P880L5745S0O0.localLedger,P880L5745S0O0.packet,P880L5745S0O0.box)]
private theorem batchOK_Part0880Block0002 : CropRoute.batchPackets batchRows_Part0880Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L1128S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1128S6O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1129S2O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1129S3O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1129S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1129S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1129S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1279S3O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1279S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1279S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1279S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1989S4O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1989S5O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1989S6O0
namespace FifthStrict.CloudRoute.Crop.P880L1989S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L1989S7O0
namespace FifthStrict.CloudRoute.Crop.P880L2283S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L2283S3O0
namespace FifthStrict.CloudRoute.Crop.P880L5164S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L5164S1O0
namespace FifthStrict.CloudRoute.Crop.P880L5172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L5172S0O0
namespace FifthStrict.CloudRoute.Crop.P880L5745S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L5745S0O0
