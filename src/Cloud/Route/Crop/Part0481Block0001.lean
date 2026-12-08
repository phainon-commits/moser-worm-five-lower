import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P481L1142S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,9,1,3,5,6,2,0,4,1,1,2,1,0,0] [6,10,0,0,0],.corner [1,72057594037927936,8,0,11,2,12,9,1,3,6,2,2,6,1,1,12,1,0,0] [0],.corner [1,72057594037927936,9,11,2,12,9,1,3,5,6,4,2,1,5,1,1,12,1,0,2,1,5,1,1,6,1,0,0] [0]],[0,1,-3,205152894808824767,2,-2,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1142S0O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,9,1,3,5,6,1,3,0] [0],.corner [1,72057594037927936,8,0,11,2,12,9,1,3,6,2,2,6,1,1,12,1,0,0] [0],.corner [3,60658928998737920,5,2,1,3,4,0,0,9221202041500672,8,9,1,3,5,6,11,2,12,0,2177462997689344,8,9,1,3,5,6,0,2,12,0] [6,10,0,0,0]],[0,1,-3,205152894808824767,2,-2,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1142S1O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1142 2 0,.corner [1,72057594037927936,9,0,11,2,12,1,3,5,6,10,2,2,7,1,1,12,1,2,1,5,1,1,1,1,0,0,0] [0]],[0,1,-7,-2780691745284533]⟩
def localLedger : Ledger := fun key => if key = (481,1142,2,0) then some [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S2O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1142 3 0,.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,10,11,0,2,12,9,1,3,5,6,10,2,2,8,1,1,12,1,2,2,6,1,1,1,1,0,0,0] [0]],[0,1,-9,-1406834451597995,2,-7,-1821652726651777]⟩
def localLedger : Ledger := fun key => if key = (481,1142,3,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S3O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1142 4 0,.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,10,0,2,12,9,1,3,5,6,10,11,2,1,6,1,1,12,1,2,0,4,1,1,12,1,0,0,2,2,5,1,1,11,1,0,0] [0]],[0,1,-9,-1097535155525534,2,-7,-1218988230276461]⟩
def localLedger : Ledger := fun key => if key = (481,1142,4,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218988230276461),(-5439393586742557,0),(-8610882487532389,-1097535155525534)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S4O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1142 5 0,.corner [1,72057594037927936,7,11,2,1,3,5,6,10,0] [0]],[0,1,-7,-1218739631577030]⟩
def localLedger : Ledger := fun key => if key = (481,1142,5,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S5O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1142 6 0,.corner [1,72057594037927936,9,0,11,2,12,1,3,5,6,10,2,2,6,1,1,12,1,0,2,1,5,1,1,10,1,0,0] [0]],[0,1,-7,-1218963010118548]⟩
def localLedger : Ledger := fun key => if key = (481,1142,6,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S6O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,4,0] [0],.corner [1,72057594037927936,9,0,11,2,12,9,1,5,6,4,2,2,7,1,1,12,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,1,5,6,4,2,0,4,1,1,2,1,0,0] [6,10,0,5,9,12,0,0,0,0,0]],[0,1,-3,205152894808824767,2,-2,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1142S7O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,6,0] [0],.corner [1,72057594037927936,8,0,2,9,1,5,6,10,11,2,1,5,1,1,9,1,0,0] [6,10,0,0,0],.corner [1,72057594037927936,7,0,2,8,1,5,6,10,2,0,3,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,5,2,1,3,4,0,0] [0]],[0,1,2,3,-5,-3229080932824647,-3,205152894808824767,-2,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1142S8O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,6,0] [0],.corner [1,72057594037927936,5,2,1,3,4,0,0] [0],.corner [2,43637527903261440,5,2,1,3,4,0,0,28420066134666496,6,0,2,8,1,5,6,0] [0],.corner [1,72057594037927936,7,0,2,8,1,5,6,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,11,2,8,1,5,6,4,10,2,2,6,1,1,8,1,0,2,1,5,1,1,10,1,0,0] [5,6,9,0,10,0,12,4,0,8,0,0,0,0,0]],[0,1,2,1,-4,10198862975142293,3,-6,16318180760227669,-1,68384298269608258,1,-5,-3229080932824647,4,-3,219301370312881648,-2,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1142S9O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,1,5,6,10,11,2,1,5,1,1,8,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,5,2,1,3,4,0,0] [0],.land 481 1142 10 0],[0,1,2,1,-9,-5862976226959171,1,-7,-4679319996767327,-7,-7204535865846030,1,-6,13579513724361997,1,-5,-3095295921430067,-5,-4167767284021389]⟩
def localLedger : Ledger := fun key => if key = (481,1142,10,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4167767284021389,-3095295921430067),(10878787173485113,13579513724361997),(-7204535865846030,-4679319996767327),(-5439393586742557,0),(-8610882487532389,-5862976226959171)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S10O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,2,8,1,3,4,10,2,2,6,1,1,8,1,0,0] [0],.land 481 1142 11 0,.corner [1,72057594037927936,8,0,2,8,1,5,6,10,11,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,8,1,5,6,10,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,0,11,2,8,1,5,6,4,10,2,2,6,1,1,8,1,0,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,1,3,4,0,0] [0]],[0,1,2,-9,-315597129791376,3,-7,-3932436549380740,-7,-7855449406613202,4,-6,15189091584272928,5,-5,-2650175266355515]⟩
def localLedger : Ledger := fun key => if key = (481,1142,11,0) then some [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2650175266355515),(10878787173485113,15189091584272928),(-7855449406613202,-3932436549380740),(-5439393586742557,0),(-8610882487532389,-315597129791376)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1142S11O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 481 1148 0 0,.corner [1,72057594037927936,8,11,0,7,2,1,3,5,10,2,1,4,1,1,7,1,0,2,3,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,8,11,0,2,1,3,5,6,10,1,1,0] [0]],[0,1,-9,-2082837726033233,2,-7,-198165589363705]⟩
def localLedger : Ledger := fun key => if key = (481,1148,0,0) then some [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-198165589363705),(-10878787173485114,-5439393586742557),(-8610882487532389,-2082837726033233)] else (none)
end FifthStrict.CloudRoute.Crop.P481L1148S0O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,8,1,3,4,10,11,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,7,8,1,3,10,11,1,5,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1148S1O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,8,1,3,4,10,11,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,7,8,1,3,10,11,2,0,3,1,1,7,1,0,0] [6,0,10,0,0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P481L1148S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0481Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P481L1142S0O0.localLedger,P481L1142S0O0.packet,P481L1142S0O0.box),(P481L1142S1O0.localLedger,P481L1142S1O0.packet,P481L1142S1O0.box),(P481L1142S2O0.localLedger,P481L1142S2O0.packet,P481L1142S2O0.box),(P481L1142S3O0.localLedger,P481L1142S3O0.packet,P481L1142S3O0.box),(P481L1142S4O0.localLedger,P481L1142S4O0.packet,P481L1142S4O0.box),(P481L1142S5O0.localLedger,P481L1142S5O0.packet,P481L1142S5O0.box),(P481L1142S6O0.localLedger,P481L1142S6O0.packet,P481L1142S6O0.box),(P481L1142S7O0.localLedger,P481L1142S7O0.packet,P481L1142S7O0.box),(P481L1142S8O0.localLedger,P481L1142S8O0.packet,P481L1142S8O0.box),(P481L1142S9O0.localLedger,P481L1142S9O0.packet,P481L1142S9O0.box),(P481L1142S10O0.localLedger,P481L1142S10O0.packet,P481L1142S10O0.box),(P481L1142S11O0.localLedger,P481L1142S11O0.packet,P481L1142S11O0.box),(P481L1148S0O0.localLedger,P481L1148S0O0.packet,P481L1148S0O0.box),(P481L1148S1O0.localLedger,P481L1148S1O0.packet,P481L1148S1O0.box),(P481L1148S2O0.localLedger,P481L1148S2O0.packet,P481L1148S2O0.box)]
private theorem batchOK_Part0481Block0001 : CropRoute.batchPackets batchRows_Part0481Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P481L1142S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S0O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S1O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S2O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S3O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S4O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S5O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S6O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S7O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S8O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S9O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S10O0
namespace FifthStrict.CloudRoute.Crop.P481L1142S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1142S11O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1148S0O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1148S1O0
namespace FifthStrict.CloudRoute.Crop.P481L1148S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0481Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0481Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P481L1148S2O0
