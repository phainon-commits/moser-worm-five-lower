import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L3029S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,0,6,1,8,0] [0],.corner [1,72057594037927936,6,5,0,6,1,4,8,2,1,4,1,1,6,1,0,0] [0],.corner [3,14017057993542400,4,2,1,4,12,0,8462764141941760,5,5,6,1,4,8,0,49577771902443776,5,5,0,6,1,8,0] [5,0,0]],[0,1,2,-6,-27196967933712784,-2,431528502873734856]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3029S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3029S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,5,0,6,10,1,4,8,1,5,0] [0],.corner [1,72057594037927936,4,2,1,4,12,0] [0],.corner [1,72057594037927936,5,5,2,1,4,8,0] [0],.corner [1,72057594037927936,6,5,0,6,1,4,8,2,2,5,1,1,1,1,0,0] [0],.corner [3,52503860776211712,4,2,1,4,12,0,8289390984640000,5,5,10,1,4,8,0,11264342277076224,5,5,6,1,4,8,0] [0],.corner [1,72057594037927936,7,5,2,10,1,4,8,9,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,5,0,6,10,1,4,8,9,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,3,-5,12916323731298582,1,-1,11790396253380733,-8,-7479166181771017,-6,-27196967933712784,4,1,5,6,-5,12916323731298582,1,-1,11790396253380733,-8,-7479166181771017,-6,-27196967933712784,-2,445676978377791737]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3029S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3029S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,1,4,8,2,2,5,1,1,1,1,0,0] [5,0,0],.corner [1,72057594037927936,6,5,6,10,1,4,8,1,4,0] [0],.corner [1,72057594037927936,8,9,5,0,6,10,1,4,8,2,3,7,1,1,10,1,0,0] [2,6,0,1,5,0,10,0,12,0,0,0,0]],[0,1,2,-6,-27196967933712784,-2,445676978377791737]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3029S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,6,1,11,4,12,1,1,0] [0],.land 783 3067 0 0,.corner [1,72057594037927936,6,9,2,6,1,8,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,6,1,8,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,6,1,4,12,1,3,0] [0]],[0,1,2,-7,3384065288385183,-7,2909524958816825,3,-6,-13658207822810817,4,3,-7,4305441243766194,4,3,4,-5,4818450961063580,-7,4305441243766194,-2,431528502873734856,-5,1026019434594772]⟩
def localLedger : Ledger := fun key => if key = (783,3067,0,0) then some [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,1026019434594772),(-16318180760227671,-13658207822810817),(2909524958816825,3384065288385183),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,5,2,6,1,11,4,12,2,0,4,1,1,5,1,0,0] [0],.land 783 3067 1 0,.corner [1,72057594037927936,7,9,5,2,6,1,4,12,2,3,6,1,1,1,1,0,0] [0]],[0,1,-7,601546883091787,2,-5,6606575289209510]⟩
def localLedger : Ledger := fun key => if key = (783,3067,1,0) then some [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,6606575289209510),(-21757574346970227,-16318180760227671),(601546883091787,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 2 0,.corner [1,72057594037927936,5,9,6,1,4,12,0] [0],.corner [1,72057594037927936,6,9,5,6,1,4,12,2,2,5,1,1,1,1,0,0] [6,0,10,9,0,5,0,0,0]],[0,1,2,-2,431528502873734856,-5,7589826380014950]⟩
def localLedger : Ledger := fun key => if key = (783,3067,2,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 5 0,.corner [1,72057594037927936,4,9,2,1,8,0] [0]],[0,1,-7,13516374698738143]⟩
def localLedger : Ledger := fun key => if key = (783,3067,5,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 6 0,.corner [1,72057594037927936,4,9,2,1,8,0] [0]],[0,1,-7,13516374698738143]⟩
def localLedger : Ledger := fun key => if key = (783,3067,6,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 7 0,.corner [1,72057594037927936,6,9,2,10,1,7,8,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,16922025559993328]⟩
def localLedger : Ledger := fun key => if key = (783,3067,7,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16922025559993328),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S7O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 13 0,.corner [1,72057594037927936,7,9,2,6,1,8,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,6,1,4,12,1,3,0] [0]],[0,1,-7,6469557774146390,2,-5,4710123177066661]⟩
def localLedger : Ledger := fun key => if key = (783,3067,13,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,4710123177066661),(-10878787173485114,-5439393586742557),(0,6469557774146390),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S13O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,10,1,7,8,12,2,1,5,1,1,3,1,0,0] [0],.land 783 3067 14 0,.corner [1,72057594037927936,7,9,2,10,1,7,8,12,2,2,5,1,1,1,1,0,0] [2,0,6,12,0,0,0]],[0,1,2,-7,13163043889252866,-5,1369009979335606]⟩
def localLedger : Ledger := fun key => if key = (783,3067,14,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S14O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [6,2,0,10,0,12,0,0,0],.corner [1,72057594037927936,5,9,2,1,8,12,0] [0],.land 783 3067 15 0,.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [6,0,0],.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,9,2,6,10,1,7,8,4,12,2,0,5,1,1,2,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,1,4,0] [0]],[0,1,2,3,-7,10465842395876318,4,-6,-355306628713797,5,4,-7,12916323731298582,5,6,-7,12916323731298582,-2,431528502873734856,-5,8492022045014946,-5,4578997090892081,-4,-15922748860273852]⟩
def localLedger : Ledger := fun key => if key = (783,3067,15,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-15922748860273852,-10878787173485114),(4578997090892081,8492022045014946),(-5439393586742557,-355306628713797),(8610882487532388,10465842395876318),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S15O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,7,8,12,1,4,0] [0],.land 783 3067 16 0,.corner [1,72057594037927936,7,9,2,10,1,7,8,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-7,14953493515958399,-5,822926546950752]⟩
def localLedger : Ledger := fun key => if key = (783,3067,16,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(822926546950752,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14953493515958399),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S16O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [0],.land 783 3067 17 0,.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,3,7,1,1,7,1,0,0] [0]],[0,1,2,-7,14650659227223021,-5,3481123985250509]⟩
def localLedger : Ledger := fun key => if key = (783,3067,17,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S17O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,6,1,4,0] [2,0,0],.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,5,6,1,4,0] [6,0,2,9,0,5,0,10,0,0,0],.corner [1,72057594037927936,6,9,5,6,1,4,12,2,1,4,1,1,6,1,0,0] [6,0,2,9,0,5,0,0,0]],[0,1,2,-3,3537118876014220,3,-4,-16318180760227671,-2,431528502873734856]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3067S18O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3067 22 0,.corner [1,72057594037927936,4,9,2,1,8,0] [0]],[0,1,-7,13516374698738143]⟩
def localLedger : Ledger := fun key => if key = (783,3067,22,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3067S22O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0028 : List (Ledger × CropRoute.Packet × Box) := [(P783L3029S4O0.localLedger,P783L3029S4O0.packet,P783L3029S4O0.box),(P783L3029S5O0.localLedger,P783L3029S5O0.packet,P783L3029S5O0.box),(P783L3029S6O0.localLedger,P783L3029S6O0.packet,P783L3029S6O0.box),(P783L3067S0O0.localLedger,P783L3067S0O0.packet,P783L3067S0O0.box),(P783L3067S1O0.localLedger,P783L3067S1O0.packet,P783L3067S1O0.box),(P783L3067S2O0.localLedger,P783L3067S2O0.packet,P783L3067S2O0.box),(P783L3067S5O0.localLedger,P783L3067S5O0.packet,P783L3067S5O0.box),(P783L3067S6O0.localLedger,P783L3067S6O0.packet,P783L3067S6O0.box),(P783L3067S7O0.localLedger,P783L3067S7O0.packet,P783L3067S7O0.box),(P783L3067S13O0.localLedger,P783L3067S13O0.packet,P783L3067S13O0.box),(P783L3067S14O0.localLedger,P783L3067S14O0.packet,P783L3067S14O0.box),(P783L3067S15O0.localLedger,P783L3067S15O0.packet,P783L3067S15O0.box),(P783L3067S16O0.localLedger,P783L3067S16O0.packet,P783L3067S16O0.box),(P783L3067S17O0.localLedger,P783L3067S17O0.packet,P783L3067S17O0.box),(P783L3067S18O0.localLedger,P783L3067S18O0.packet,P783L3067S18O0.box),(P783L3067S22O0.localLedger,P783L3067S22O0.packet,P783L3067S22O0.box)]
private theorem batchOK_Part0783Block0028 : CropRoute.batchPackets batchRows_Part0783Block0028 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L3029S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3029S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3029S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3029S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3029S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3029S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S7O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S13O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S14O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S15O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S16O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S17O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S18O0
namespace FifthStrict.CloudRoute.Crop.P783L3067S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0028 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0028 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3067S22O0
