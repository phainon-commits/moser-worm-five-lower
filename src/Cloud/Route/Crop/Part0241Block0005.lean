import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P241L282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,9,3,4,10,2,0,3,1,1,5,1,0,0] [2,9,1,12,0,0,0,0,0],.corner [1,72057594037927936,5,0,5,9,3,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,5,9,1,3,10,0] [0],.corner [1,72057594037927936,8,0,2,5,9,1,3,7,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,5,9,1,3,4,10,0] [0],.corner [1,72057594037927936,5,0,5,9,3,10,0] [10,2,9,12,0,0,0,0,0]],[0,1,2,3,4,5,-5,-6458161865649292,3,-8,2719696793371278,-6,13598483966856391,6,-4,19037877553598947,-2,82238013867330617,-3,208690013684838987,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L282S0O0
namespace FifthStrict.CloudRoute.Crop.P241L282S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,9,3,4,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,5,9,3,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,5,9,1,3,10,0] [2,10,0,0,0]],[0,1,2,3,1,-4,19037877553598947,-2,82238013867330617,-3,208690013684838987,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L282S1O0
namespace FifthStrict.CloudRoute.Crop.P241L282S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,9,3,4,10,0] [2,12,0,0,0],.corner [1,72057594037927936,5,0,5,9,3,10,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L282S2O0
namespace FifthStrict.CloudRoute.Crop.P241L282S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,9,1,3,4,10,2,1,6,1,1,12,1,2,1,5,1,1,9,1,0,0,0] [0],.land 241 282 5 0],[0,1,-7,-12117357054941382]⟩
def localLedger : Ledger := fun key => if key = (241,282,5,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12117357054941382,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P241L282S5O0
namespace FifthStrict.CloudRoute.Crop.P241L282S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,4,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,12,9,3,4,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,5,12,9,3,4,0] [2,9,10,0,4,0,6,0,5,0,1,0,0,0,0],.corner [1,72057594037927936,5,0,2,12,3,4,0] [0],.corner [1,72057594037927936,8,0,5,12,9,3,7,4,10,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,0,5,9,3,7,4,2,1,4,1,1,9,1,0,0] [2,9,10,0,6,0,12,0,4,0,0,0,0]],[0,1,2,-7,-11839963420357035,-2,82238013867330617,0,3,4,-7,-11839963420357035,-2,82238013867330617,-3,219301370312881648,5,6,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L282S8O0
namespace FifthStrict.CloudRoute.Crop.P241L282S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,12,9,3,4,10,2,1,5,1,1,12,1,0,0] [2,12,0,9,4,0,0,0,0],.land 241 282 9 0],[0,1,-7,-12117357054941382]⟩
def localLedger : Ledger := fun key => if key = (241,282,9,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12117357054941382,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P241L282S9O0
namespace FifthStrict.CloudRoute.Crop.P241L307S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,7,0] [0],.land 241 307 0 0],[0,1,-5,-8021411016049477]⟩
def localLedger : Ledger := fun key => if key = (241,307,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8021411016049477,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L307S0O0
namespace FifthStrict.CloudRoute.Crop.P241L307S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,7,0] [0],.land 241 307 1 0],[0,1,-5,-8592297392878126]⟩
def localLedger : Ledger := fun key => if key = (241,307,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8592297392878126,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L307S1O0
namespace FifthStrict.CloudRoute.Crop.P241L307S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,7,0] [0],.land 241 307 2 0],[0,1,-5,-8081858690536014]⟩
def localLedger : Ledger := fun key => if key = (241,307,2,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8081858690536014,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L307S2O0
namespace FifthStrict.CloudRoute.Crop.P241L326S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,2,12,9,1,7,1,6,0] [0],.land 241 326 2 0],[0,1,-5,-8453322793560936]⟩
def localLedger : Ledger := fun key => if key = (241,326,2,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8453322793560936,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L326S2O0
namespace FifthStrict.CloudRoute.Crop.P241L326S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,12,9,1,4,10,1,1,0] [2,12,0,9,0,0,0],.corner [1,72057594037927936,8,0,5,12,9,1,3,7,10,2,2,6,1,1,9,1,0,0] [0]],[0,1,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L326S3O0
namespace FifthStrict.CloudRoute.Crop.P241L326S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,12,9,1,4,10,1,1,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,5,12,9,1,3,7,4,10,2,1,5,1,1,12,1,0,2,3,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,1,3,4,10,2,2,6,1,1,9,1,0,0] [0]],[0,0,1,2,3,-4,13598483966856391,-2,82238013867330617,-3,215764251436867428,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L326S5O0
namespace FifthStrict.CloudRoute.Crop.P241L340S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,11,2,5,12,9,1,3,7,2,0,5,1,1,11,1,2,1,5,1,1,2,1,0,0,0] [0],.land 241 340 0 0],[0,1,-5,-7613565033794805]⟩
def localLedger : Ledger := fun key => if key = (241,340,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7613565033794805,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L340S0O0
namespace FifthStrict.CloudRoute.Crop.P241L340S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 241 340 1 0],[0,1,-5,-8090321854955769]⟩
def localLedger : Ledger := fun key => if key = (241,340,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8090321854955769,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L340S1O0
namespace FifthStrict.CloudRoute.Crop.P241L340S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 241 340 2 0],[0,1,-5,-8569804614899187]⟩
def localLedger : Ledger := fun key => if key = (241,340,2,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8569804614899187,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L340S2O0
namespace FifthStrict.CloudRoute.Crop.P241L340S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 241 340 6 0,.corner [1,72057594037927936,6,0,5,12,9,3,4,0] [0]],[0,1,-5,-751933243576764]⟩
def localLedger : Ledger := fun key => if key = (241,340,6,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-751933243576764),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L340S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0241Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P241L282S0O0.localLedger,P241L282S0O0.packet,P241L282S0O0.box),(P241L282S1O0.localLedger,P241L282S1O0.packet,P241L282S1O0.box),(P241L282S2O0.localLedger,P241L282S2O0.packet,P241L282S2O0.box),(P241L282S5O0.localLedger,P241L282S5O0.packet,P241L282S5O0.box),(P241L282S8O0.localLedger,P241L282S8O0.packet,P241L282S8O0.box),(P241L282S9O0.localLedger,P241L282S9O0.packet,P241L282S9O0.box),(P241L307S0O0.localLedger,P241L307S0O0.packet,P241L307S0O0.box),(P241L307S1O0.localLedger,P241L307S1O0.packet,P241L307S1O0.box),(P241L307S2O0.localLedger,P241L307S2O0.packet,P241L307S2O0.box),(P241L326S2O0.localLedger,P241L326S2O0.packet,P241L326S2O0.box),(P241L326S3O0.localLedger,P241L326S3O0.packet,P241L326S3O0.box),(P241L326S5O0.localLedger,P241L326S5O0.packet,P241L326S5O0.box),(P241L340S0O0.localLedger,P241L340S0O0.packet,P241L340S0O0.box),(P241L340S1O0.localLedger,P241L340S1O0.packet,P241L340S1O0.box),(P241L340S2O0.localLedger,P241L340S2O0.packet,P241L340S2O0.box),(P241L340S6O0.localLedger,P241L340S6O0.packet,P241L340S6O0.box)]
private theorem batchOK_Part0241Block0005 : CropRoute.batchPackets batchRows_Part0241Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P241L282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S0O0
namespace FifthStrict.CloudRoute.Crop.P241L282S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S1O0
namespace FifthStrict.CloudRoute.Crop.P241L282S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S2O0
namespace FifthStrict.CloudRoute.Crop.P241L282S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S5O0
namespace FifthStrict.CloudRoute.Crop.P241L282S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S8O0
namespace FifthStrict.CloudRoute.Crop.P241L282S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L282S9O0
namespace FifthStrict.CloudRoute.Crop.P241L307S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L307S0O0
namespace FifthStrict.CloudRoute.Crop.P241L307S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L307S1O0
namespace FifthStrict.CloudRoute.Crop.P241L307S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L307S2O0
namespace FifthStrict.CloudRoute.Crop.P241L326S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L326S2O0
namespace FifthStrict.CloudRoute.Crop.P241L326S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L326S3O0
namespace FifthStrict.CloudRoute.Crop.P241L326S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L326S5O0
namespace FifthStrict.CloudRoute.Crop.P241L340S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L340S0O0
namespace FifthStrict.CloudRoute.Crop.P241L340S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L340S1O0
namespace FifthStrict.CloudRoute.Crop.P241L340S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L340S2O0
namespace FifthStrict.CloudRoute.Crop.P241L340S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L340S6O0
