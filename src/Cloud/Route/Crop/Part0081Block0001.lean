import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P81L32S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,0),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,1,11,3,4,2,0,3,1,1,9,1,0,0] [2,10,0,9,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P81L32S0O0
namespace FifthStrict.CloudRoute.Crop.P81L32S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 81 32 5 0,.corner [1,72057594037927936,8,0,9,5,10,1,11,3,4,2,3,7,1,1,1,1,0,0] [0]],[0,1,-5,-2268350001883879]⟩
def localLedger : Ledger := fun key => if key = (81,32,5,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2268350001883879),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L32S5O0
namespace FifthStrict.CloudRoute.Crop.P81L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,1,5,0] [0],.land 81 35 1 0],[0,1,-5,-5999310636030813]⟩
def localLedger : Ledger := fun key => if key = (81,35,1,0) then some [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-5999310636030813,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P81L35S1O0
namespace FifthStrict.CloudRoute.Crop.P81L36S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 81 36 0 0],[0,1,-5,-6122502460525875]⟩
def localLedger : Ledger := fun key => if key = (81,36,0,0) then some [(58951981266903670,61310060517579817),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-6122502460525875,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L36S0O0
namespace FifthStrict.CloudRoute.Crop.P81L36S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,5,1,11,7,4,12,2,0,4,1,1,9,1,0,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,10,1,11,7,4,2,0,4,1,1,2,1,0,0] [0]],[0,1,-8,1359848396685639]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P81L36S1O0
namespace FifthStrict.CloudRoute.Crop.P81L36S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,1,3,0] [0],.land 81 36 2 0],[0,1,-5,-5753435713654595]⟩
def localLedger : Ledger := fun key => if key = (81,36,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-5753435713654595,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P81L36S2O0
namespace FifthStrict.CloudRoute.Crop.P81L36S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,1,5,0] [0],.land 81 36 3 0],[0,1,-5,-5911019907208020]⟩
def localLedger : Ledger := fun key => if key = (81,36,3,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-5911019907208020,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P81L36S3O0
namespace FifthStrict.CloudRoute.Crop.P81L38S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,1,3,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,3,7,1,3,0] [0],.land 81 38 2 0],[0,1,2,-9,-4255796443777824,-5,-4886915042886837]⟩
def localLedger : Ledger := fun key => if key = (81,38,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-4886915042886837,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4255796443777824,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P81L38S2O0
namespace FifthStrict.CloudRoute.Crop.P81L38S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,1,5,0] [0],.corner [1,72057594037927936,8,0,9,5,2,10,1,3,7,2,0,4,1,1,9,1,0,0] [0],.land 81 38 3 0,.corner [1,72057594037927936,8,0,8,5,2,10,1,3,7,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,-3741561026805853,3,-8,2019476042443804,-5,-5044499236440262]⟩
def localLedger : Ledger := fun key => if key = (81,38,3,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-5044499236440262,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2019476042443804),(-3741561026805853,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P81L38S3O0
namespace FifthStrict.CloudRoute.Crop.P81L38S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,7,12,1,1,0] [0],.land 81 38 5 0],[0,1,-5,-6291518591373418]⟩
def localLedger : Ledger := fun key => if key = (81,38,5,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6291518591373418,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L38S5O0
namespace FifthStrict.CloudRoute.Crop.P81L39S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 81 39 2 0,.corner [5,37261845791505664,5,0,2,1,3,4,0,17593255923092480,5,0,8,5,1,7,0,8708037076912896,5,0,2,5,1,7,0,5101405292906240,4,0,2,1,7,0,3393049953510656,5,0,2,5,1,4,0] [0]],[0,1,-5,-3147023185886134]⟩
def localLedger : Ledger := fun key => if key = (81,39,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3147023185886134),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L39S2O0
namespace FifthStrict.CloudRoute.Crop.P81L39S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 81 39 4 0,.corner [5,37261845791505664,5,0,2,1,3,4,0,17593255923092480,5,0,8,5,1,7,0,8708037076912896,5,0,2,5,1,7,0,5101405292906240,4,0,2,1,7,0,3393049953510656,5,0,2,5,1,4,0] [0]],[0,1,-5,-3147023185886134]⟩
def localLedger : Ledger := fun key => if key = (81,39,4,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-4305441243766195,-3147023185886134),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L39S4O0
namespace FifthStrict.CloudRoute.Crop.P81L44S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 81 44 2 0,.corner [4,46422744257843968,5,0,2,1,3,4,0,8669084730891008,5,0,5,1,3,4,0,700963913912576,5,0,2,5,1,4,0,16264801135280384,5,0,2,5,1,7,0] [0]],[0,1,-5,-3147021744734253]⟩
def localLedger : Ledger := fun key => if key = (81,44,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3147021744734253),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L44S2O0
namespace FifthStrict.CloudRoute.Crop.P81L49S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,11,7,12,2,1,4,1,1,10,1,0,0] [0],.land 81 49 0 0],[0,1,-5,-5513329722257054]⟩
def localLedger : Ledger := fun key => if key = (81,49,0,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5513329722257054,-4305441243766195),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L49S0O0
namespace FifthStrict.CloudRoute.Crop.P81L49S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-509943148757115,-339962099171410),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,11,7,12,2,1,4,1,1,10,1,0,0] [0],.land 81 49 1 0],[0,1,-5,-5615946221350527]⟩
def localLedger : Ledger := fun key => if key = (81,49,1,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5615946221350527,-4305441243766195),(-509943148757115,-339962099171410),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L49S1O0
namespace FifthStrict.CloudRoute.Crop.P81L49S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,11,7,12,2,1,4,1,1,10,1,0,0] [0],.land 81 49 2 0],[0,1,-5,-5719856154256980]⟩
def localLedger : Ledger := fun key => if key = (81,49,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5719856154256980,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P81L49S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0081Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P81L32S0O0.localLedger,P81L32S0O0.packet,P81L32S0O0.box),(P81L32S5O0.localLedger,P81L32S5O0.packet,P81L32S5O0.box),(P81L35S1O0.localLedger,P81L35S1O0.packet,P81L35S1O0.box),(P81L36S0O0.localLedger,P81L36S0O0.packet,P81L36S0O0.box),(P81L36S1O0.localLedger,P81L36S1O0.packet,P81L36S1O0.box),(P81L36S2O0.localLedger,P81L36S2O0.packet,P81L36S2O0.box),(P81L36S3O0.localLedger,P81L36S3O0.packet,P81L36S3O0.box),(P81L38S2O0.localLedger,P81L38S2O0.packet,P81L38S2O0.box),(P81L38S3O0.localLedger,P81L38S3O0.packet,P81L38S3O0.box),(P81L38S5O0.localLedger,P81L38S5O0.packet,P81L38S5O0.box),(P81L39S2O0.localLedger,P81L39S2O0.packet,P81L39S2O0.box),(P81L39S4O0.localLedger,P81L39S4O0.packet,P81L39S4O0.box),(P81L44S2O0.localLedger,P81L44S2O0.packet,P81L44S2O0.box),(P81L49S0O0.localLedger,P81L49S0O0.packet,P81L49S0O0.box),(P81L49S1O0.localLedger,P81L49S1O0.packet,P81L49S1O0.box),(P81L49S2O0.localLedger,P81L49S2O0.packet,P81L49S2O0.box)]
private theorem batchOK_Part0081Block0001 : CropRoute.batchPackets batchRows_Part0081Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P81L32S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L32S0O0
namespace FifthStrict.CloudRoute.Crop.P81L32S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L32S5O0
namespace FifthStrict.CloudRoute.Crop.P81L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L35S1O0
namespace FifthStrict.CloudRoute.Crop.P81L36S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L36S0O0
namespace FifthStrict.CloudRoute.Crop.P81L36S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L36S1O0
namespace FifthStrict.CloudRoute.Crop.P81L36S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L36S2O0
namespace FifthStrict.CloudRoute.Crop.P81L36S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L36S3O0
namespace FifthStrict.CloudRoute.Crop.P81L38S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L38S2O0
namespace FifthStrict.CloudRoute.Crop.P81L38S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L38S3O0
namespace FifthStrict.CloudRoute.Crop.P81L38S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L38S5O0
namespace FifthStrict.CloudRoute.Crop.P81L39S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L39S2O0
namespace FifthStrict.CloudRoute.Crop.P81L39S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L39S4O0
namespace FifthStrict.CloudRoute.Crop.P81L44S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L44S2O0
namespace FifthStrict.CloudRoute.Crop.P81L49S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L49S0O0
namespace FifthStrict.CloudRoute.Crop.P81L49S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L49S1O0
namespace FifthStrict.CloudRoute.Crop.P81L49S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0081Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0081Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P81L49S2O0
