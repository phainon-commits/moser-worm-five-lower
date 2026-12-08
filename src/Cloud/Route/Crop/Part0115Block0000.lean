import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P115L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,11,12,0] [0],.land 115 62 0 0,.corner [1,72057594037927936,6,0,2,5,3,11,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,4074604020689752,-5,-11660552260993580]⟩
def localLedger : Ledger := fun key => if key = (115,62,0,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11660552260993580,-8610882487532389),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(0,5439393586742556),(0,4074604020689752)] else (none)
end FifthStrict.CloudRoute.Crop.P115L62S0O0
namespace FifthStrict.CloudRoute.Crop.P115L62S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,3,11,12,2,0,3,1,1,2,1,0,0] [0],.land 115 62 1 0],[0,1,-5,-12142353834313139]⟩
def localLedger : Ledger := fun key => if key = (115,62,1,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12142353834313139,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L62S1O0
namespace FifthStrict.CloudRoute.Crop.P115L62S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,3,11,12,2,0,3,1,1,2,1,0,0] [0],.land 115 62 2 0],[0,1,-5,-11173558938023589]⟩
def localLedger : Ledger := fun key => if key = (115,62,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11173558938023589,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L62S2O0
namespace FifthStrict.CloudRoute.Crop.P115L62S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,6,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,3,11,12,2,0,3,1,1,2,1,0,0] [0],.land 115 62 3 0,.corner [1,72057594037927936,7,0,2,5,6,3,11,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,1,-9,2985994639337696,3,-6,21403631047935627,-5,-11152069201753657,-4,16566189307963350]⟩
def localLedger : Ledger := fun key => if key = (115,62,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16566189307963350,21757574346970226),(-11152069201753657,-8610882487532389),(16318180760227669,21403631047935627),(-12916323731298583,-10763603109415486),(0,5439393586742556),(0,2985994639337696)] else (none)
end FifthStrict.CloudRoute.Crop.P115L62S3O0
namespace FifthStrict.CloudRoute.Crop.P115L79S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(10878787173485113,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,10,11,3,4,12,2,1,5,1,1,10,1,0,0] [2,12,0,9,10,0,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P115L79S0O0
namespace FifthStrict.CloudRoute.Crop.P115L79S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,6,3,4,0] [0],.land 115 79 2 0,.corner [1,72057594037927936,7,0,5,6,11,3,4,12,2,1,5,1,1,6,1,0,0] [0]],[0,1,-7,-9439659390543080,2,-5,-756175994713717]⟩
def localLedger : Ledger := fun key => if key = (115,79,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-756175994713717),(16318180760227669,21757574346970226),(-9439659390543080,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L79S2O0
namespace FifthStrict.CloudRoute.Crop.P115L79S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,5,1,11,2,1,4,1,1,2,1,0,0] [12,5,9,0,1,0,4,0,0,0,0],.land 115 79 3 0,.corner [1,72057594037927936,8,0,9,2,5,1,11,4,12,2,1,4,1,1,2,1,0,2,3,5,1,1,0,1,0,0] [0]],[0,1,2,-9,4109229856352798,-5,-7207289907090160]⟩
def localLedger : Ledger := fun key => if key = (115,79,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-7207289907090160,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4109229856352798)] else (none)
end FifthStrict.CloudRoute.Crop.P115L79S3O0
namespace FifthStrict.CloudRoute.Crop.P115L79S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,11,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,11,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,5,1,11,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,-3,21222713256085320,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P115L79S4O0
namespace FifthStrict.CloudRoute.Crop.P115L79S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,5,3,11,2,1,4,1,1,2,1,0,0] [0],.land 115 79 7 0,.corner [1,72057594037927936,8,0,9,2,5,6,3,11,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-9,4280845825193229,-5,-7712103793641671]⟩
def localLedger : Ledger := fun key => if key = (115,79,7,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7712103793641671,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4280845825193229)] else (none)
end FifthStrict.CloudRoute.Crop.P115L79S7O0
namespace FifthStrict.CloudRoute.Crop.P115L79S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,11,0] [12,10,4,0,0,0,0],.land 115 79 8 0,.corner [1,72057594037927936,7,0,2,5,6,3,11,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,3904494055564714,-5,-7199720256836475]⟩
def localLedger : Ledger := fun key => if key = (115,79,8,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7199720256836475,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,3904494055564714)] else (none)
end FifthStrict.CloudRoute.Crop.P115L79S8O0
namespace FifthStrict.CloudRoute.Crop.P115L96S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 115 96 0 0,.corner [1,72057594037927936,5,0,5,1,11,4,0] [0]],[0,1,-5,-1822632709930693]⟩
def localLedger : Ledger := fun key => if key = (115,96,0,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-1822632709930693),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P115L96S0O0
namespace FifthStrict.CloudRoute.Crop.P115L111S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,1,3,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,3,7,0] [0]],[0,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P115L111S0O0
namespace FifthStrict.CloudRoute.Crop.P115L111S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 115 111 1 0,.corner [1,72057594037927936,7,0,9,5,1,3,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,-833546395160062]⟩
def localLedger : Ledger := fun key => if key = (115,111,1,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-833546395160062),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L111S1O0
namespace FifthStrict.CloudRoute.Crop.P115L111S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 115 111 2 0,.corner [1,72057594037927936,7,0,9,5,6,3,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,-34386604450839]⟩
def localLedger : Ledger := fun key => if key = (115,111,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-34386604450839),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L111S2O0
namespace FifthStrict.CloudRoute.Crop.P115L111S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 115 111 3 0,.corner [1,72057594037927936,5,0,5,6,3,4,0] [0]],[0,1,-5,-833546395160062]⟩
def localLedger : Ledger := fun key => if key = (115,111,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-833546395160062),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P115L111S3O0
namespace FifthStrict.CloudRoute.Crop.P115L354S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,3,11,4,12,2,1,5,1,1,5,1,0,0] [0],.land 115 354 0 0],[0,1,-7,-11622854610096698]⟩
def localLedger : Ledger := fun key => if key = (115,354,0,0) then some [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-11622854610096698,-8610882487532389),(0,5439393586742556),(0,538180155470774)] else (none)
end FifthStrict.CloudRoute.Crop.P115L354S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0115Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P115L62S0O0.localLedger,P115L62S0O0.packet,P115L62S0O0.box),(P115L62S1O0.localLedger,P115L62S1O0.packet,P115L62S1O0.box),(P115L62S2O0.localLedger,P115L62S2O0.packet,P115L62S2O0.box),(P115L62S3O0.localLedger,P115L62S3O0.packet,P115L62S3O0.box),(P115L79S0O0.localLedger,P115L79S0O0.packet,P115L79S0O0.box),(P115L79S2O0.localLedger,P115L79S2O0.packet,P115L79S2O0.box),(P115L79S3O0.localLedger,P115L79S3O0.packet,P115L79S3O0.box),(P115L79S4O0.localLedger,P115L79S4O0.packet,P115L79S4O0.box),(P115L79S7O0.localLedger,P115L79S7O0.packet,P115L79S7O0.box),(P115L79S8O0.localLedger,P115L79S8O0.packet,P115L79S8O0.box),(P115L96S0O0.localLedger,P115L96S0O0.packet,P115L96S0O0.box),(P115L111S0O0.localLedger,P115L111S0O0.packet,P115L111S0O0.box),(P115L111S1O0.localLedger,P115L111S1O0.packet,P115L111S1O0.box),(P115L111S2O0.localLedger,P115L111S2O0.packet,P115L111S2O0.box),(P115L111S3O0.localLedger,P115L111S3O0.packet,P115L111S3O0.box),(P115L354S0O0.localLedger,P115L354S0O0.packet,P115L354S0O0.box)]
private theorem batchOK_Part0115Block0000 : CropRoute.batchPackets batchRows_Part0115Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P115L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L62S0O0
namespace FifthStrict.CloudRoute.Crop.P115L62S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L62S1O0
namespace FifthStrict.CloudRoute.Crop.P115L62S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L62S2O0
namespace FifthStrict.CloudRoute.Crop.P115L62S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L62S3O0
namespace FifthStrict.CloudRoute.Crop.P115L79S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S0O0
namespace FifthStrict.CloudRoute.Crop.P115L79S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S2O0
namespace FifthStrict.CloudRoute.Crop.P115L79S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S3O0
namespace FifthStrict.CloudRoute.Crop.P115L79S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S4O0
namespace FifthStrict.CloudRoute.Crop.P115L79S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S7O0
namespace FifthStrict.CloudRoute.Crop.P115L79S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L79S8O0
namespace FifthStrict.CloudRoute.Crop.P115L96S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L96S0O0
namespace FifthStrict.CloudRoute.Crop.P115L111S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L111S0O0
namespace FifthStrict.CloudRoute.Crop.P115L111S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L111S1O0
namespace FifthStrict.CloudRoute.Crop.P115L111S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L111S2O0
namespace FifthStrict.CloudRoute.Crop.P115L111S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L111S3O0
namespace FifthStrict.CloudRoute.Crop.P115L354S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0115Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0115Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P115L354S0O0
