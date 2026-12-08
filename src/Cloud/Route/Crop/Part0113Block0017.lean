import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L1306S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,7,0] [0],.land 113 1306 0 0],[0,1,-5,-6753069098464558]⟩
def localLedger : Ledger := fun key => if key = (113,1306,0,0) then some [(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753069098464558,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,12,2,1,4,1,1,10,1,0,0] [0],.land 113 1306 1 0],[0,1,-5,-6753032349091599]⟩
def localLedger : Ledger := fun key => if key = (113,1306,1,0) then some [(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753032349091599,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,7,2,2,5,1,1,1,1,0,0] [0],.land 113 1306 2 0],[0,1,-5,-7673048577673114]⟩
def localLedger : Ledger := fun key => if key = (113,1306,2,0) then some [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7673048577673114,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1306 3 0,.corner [1,72057594037927936,6,0,5,10,1,3,4,0] [0]],[0,1,-5,-1478848090503560]⟩
def localLedger : Ledger := fun key => if key = (113,1306,3,0) then some [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-1478848090503560),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,0),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1306 4 0,.corner [1,72057594037927936,8,0,9,5,10,1,11,3,4,2,2,6,1,1,10,1,0,0] [0]],[0,1,-5,-165686349427049]⟩
def localLedger : Ledger := fun key => if key = (113,1306,4,0) then some [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-165686349427049),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S4O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1306 5 0,.corner [1,72057594037927936,8,0,9,5,10,1,11,3,4,2,3,7,1,1,1,1,0,0] [0]],[0,1,-5,-1478853134535142]⟩
def localLedger : Ledger := fun key => if key = (113,1306,5,0) then some [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1478853134535142),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1306S5O0
namespace FifthStrict.CloudRoute.Crop.P113L1308S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,10,1,7,12,2,0,3,1,1,2,1,0,0] [2,0,5,0,0],.corner [1,72057594037927936,6,0,2,5,1,7,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L1308S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1308S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,5,1,11,7,2,2,6,1,1,5,1,0,0] [0],.land 113 1308 1 0],[0,1,-5,-8109532409526280]⟩
def localLedger : Ledger := fun key => if key = (113,1308,1,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8109532409526280,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1308S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1314S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,7,0] [0],.land 113 1314 0 0,.corner [1,72057594037927936,5,0,2,5,1,7,0] [0]],[0,1,2,-6,4486746797276906,-5,-6782099661950558]⟩
def localLedger : Ledger := fun key => if key = (113,1314,0,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-6782099661950558,-4305441243766195),(0,4486746797276906),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1314S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1314S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,11,7,2,0,3,1,1,9,1,0,0] [0],.land 113 1314 1 0],[0,1,-5,-8259309883341637]⟩
def localLedger : Ledger := fun key => if key = (113,1314,1,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8259309883341637,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1314S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1332S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83564433445835949,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1332 2 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,12,1,1,0] [0]],[0,1,-6,2684228244145960]⟩
def localLedger : Ledger := fun key => if key = (113,1332,2,0) then some [(58951981266903670,61310060517579817),(83564433445835949,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2684228244145960),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1332S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1332S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,83564433445835949),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1332 3 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,12,1,1,0] [0]],[0,1,-6,2680804067277277]⟩
def localLedger : Ledger := fun key => if key = (113,1332,3,0) then some [(58951981266903670,61310060517579817),(83122293586334172,83564433445835949),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2680804067277277),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1332S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1333S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1333 2 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,12,1,1,0] [0]],[0,1,-6,2237518719122872]⟩
def localLedger : Ledger := fun key => if key = (113,1333,2,0) then some [(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2237518719122872),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1333S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1333S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1333 3 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,12,1,1,0] [0]],[0,1,-6,2226651713366012]⟩
def localLedger : Ledger := fun key => if key = (113,1333,3,0) then some [(58951981266903670,60131020892241743),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2226651713366012),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1333S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1334 1 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,12,1,1,0] [0]],[0,1,-6,2487912373221208]⟩
def localLedger : Ledger := fun key => if key = (113,1334,1,0) then some [(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2487912373221208),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1334S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1348S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(0,2719696793371278),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 1348 2 0,.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,1,1,0] [0]],[0,1,-6,2348390856765270]⟩
def localLedger : Ledger := fun key => if key = (113,1348,2,0) then some [(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(0,2348390856765270),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1348S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0017 : List (Ledger × CropRoute.Packet × Box) := [(P113L1306S0O0.localLedger,P113L1306S0O0.packet,P113L1306S0O0.box),(P113L1306S1O0.localLedger,P113L1306S1O0.packet,P113L1306S1O0.box),(P113L1306S2O0.localLedger,P113L1306S2O0.packet,P113L1306S2O0.box),(P113L1306S3O0.localLedger,P113L1306S3O0.packet,P113L1306S3O0.box),(P113L1306S4O0.localLedger,P113L1306S4O0.packet,P113L1306S4O0.box),(P113L1306S5O0.localLedger,P113L1306S5O0.packet,P113L1306S5O0.box),(P113L1308S0O0.localLedger,P113L1308S0O0.packet,P113L1308S0O0.box),(P113L1308S1O0.localLedger,P113L1308S1O0.packet,P113L1308S1O0.box),(P113L1314S0O0.localLedger,P113L1314S0O0.packet,P113L1314S0O0.box),(P113L1314S1O0.localLedger,P113L1314S1O0.packet,P113L1314S1O0.box),(P113L1332S2O0.localLedger,P113L1332S2O0.packet,P113L1332S2O0.box),(P113L1332S3O0.localLedger,P113L1332S3O0.packet,P113L1332S3O0.box),(P113L1333S2O0.localLedger,P113L1333S2O0.packet,P113L1333S2O0.box),(P113L1333S3O0.localLedger,P113L1333S3O0.packet,P113L1333S3O0.box),(P113L1334S1O0.localLedger,P113L1334S1O0.packet,P113L1334S1O0.box),(P113L1348S2O0.localLedger,P113L1348S2O0.packet,P113L1348S2O0.box)]
private theorem batchOK_Part0113Block0017 : CropRoute.batchPackets batchRows_Part0113Block0017 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L1306S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S4O0
namespace FifthStrict.CloudRoute.Crop.P113L1306S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1306S5O0
namespace FifthStrict.CloudRoute.Crop.P113L1308S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1308S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1308S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1308S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1314S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1314S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1314S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1314S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1332S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1332S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1332S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1332S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1333S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1333S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1333S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1333S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1334S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1348S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0017 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0017 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1348S2O0
