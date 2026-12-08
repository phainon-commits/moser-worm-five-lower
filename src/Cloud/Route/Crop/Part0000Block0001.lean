import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L246S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,1,7,0] [0]],[0,0,-2,33602629322135091]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S7O0
namespace FifthStrict.CloudRoute.Crop.P0L823S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 823 0 0,.corner [2,57079718925954816,4,4,9,2,1,0,14977875111973120,5,4,9,2,10,1,0] [0]],[0,1,-7,-15049079355601591,2,-5,-9071049488817999]⟩
def localLedger : Ledger := fun key => if key = (0,823,0,0) then some [(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-9071049488817999),(-19037877553598949,-16318180760227671),(-15049079355601591,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L823S0O0
namespace FifthStrict.CloudRoute.Crop.P0L823S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 823 1 0,.corner [2,57079718925954816,4,4,9,2,1,0,14977875111973120,5,4,9,2,10,1,0] [0]],[0,1,-7,-15468010678123058,2,-5,-8655347787661312]⟩
def localLedger : Ledger := fun key => if key = (0,823,1,0) then some [(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8655347787661312),(-21757574346970227,-19037877553598949),(-15468010678123058,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L823S1O0
namespace FifthStrict.CloudRoute.Crop.P0L823S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 0 823 3 0,.corner [1,72057594037927936,7,4,9,2,10,1,7,8,2,1,4,1,1,2,1,0,0] [0]],[0,1,-7,-9063473353380852]⟩
def localLedger : Ledger := fun key => if key = (0,823,3,0) then some [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9063473353380852),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L823S3O0
namespace FifthStrict.CloudRoute.Crop.P0L991S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,9,2,1,0] [0],.corner [1,72057594037927936,5,4,9,5,2,1,0] [0],.corner [1,72057594037927936,6,4,9,5,6,1,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.corner [1,72057594037927936,7,4,9,5,6,10,1,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,4,9,5,1,7,0] [0]],[0,0,1,0,0,2,3,4,-7,-13992684042240132,-5,-10225422953944712,0,-3,7516377611530217,-9,-3498171010560034,0,-3,7958517471031995,-8,-5609374636328262,-6,-20397725950284588,-1,67794778456939221,-9,-3767261088295421,0,-3,8842797190035550,5,-2,33602629322135091]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L991S0O0
namespace FifthStrict.CloudRoute.Crop.P0L991S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 991 1 0],[0,1,-7,-14212401337404641]⟩
def localLedger : Ledger := fun key => if key = (0,991,1,0) then some [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14212401337404641,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L991S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 1203 0 0],[0,1,-7,-14592996578746050]⟩
def localLedger : Ledger := fun key => if key = (0,1203,0,0) then some [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14592996578746050,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1203S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 1203 1 0],[0,1,-7,-15144568638068773]⟩
def localLedger : Ledger := fun key => if key = (0,1203,1,0) then some [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15144568638068773,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1203S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,9,2,1,0] [0],.corner [1,72057594037927936,5,4,9,5,10,1,0] [0],.corner [1,72057594037927936,6,4,9,5,10,1,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.corner [1,72057594037927936,6,4,9,5,10,1,7,1,1,0] [0],.corner [1,72057594037927936,6,4,9,5,10,1,7,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,4,9,5,1,7,0] [0]],[0,0,1,2,-7,-15069044353181680,-8,-6119317785085377,-1,73100456770960552,0,0,3,4,-7,-15069044353181680,-8,-6119317785085377,-1,73100456770960552,-6,-19037877553598949,0,5,-1,73100456770960552,6,-6,-19037877553598949,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L1203S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 1443 0 0],[0,1,-7,-14233038632337104]⟩
def localLedger : Ledger := fun key => if key = (0,1443,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14233038632337104,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1443S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,6,1,4,0] [0],.land 0 1443 1 0],[0,1,-7,-14164711459942519]⟩
def localLedger : Ledger := fun key => if key = (0,1443,1,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14164711459942519,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1443S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,4820725570359040,4,9,5,1,4,0,60900172658912000,4,9,2,1,4,0,6336695808656896,6,9,2,10,1,12,4,0] [4,0,9,0,10,0,6,0,8,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L1443S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,60697551071639552,4,9,2,1,4,0,6451771803297280,6,9,2,10,1,12,4,0,4908271162991104,4,9,5,1,4,0] [4,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L1443S3O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 1443 4 0,.corner [1,72057594037927936,7,9,5,2,10,1,7,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-10020724623105527]⟩
def localLedger : Ledger := fun key => if key = (0,1443,4,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10020724623105527),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1443S4O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 1443 5 0,.corner [1,72057594037927936,6,9,2,10,1,7,4,0] [0]],[0,1,-7,-9736212418806172]⟩
def localLedger : Ledger := fun key => if key = (0,1443,5,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-9736212418806172),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1443S5O0
namespace FifthStrict.CloudRoute.Crop.P0L1498S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,6,1,4,0] [0],.land 0 1498 0 0],[0,1,-7,-12295732746678511]⟩
def localLedger : Ledger := fun key => if key = (0,1498,0,0) then some [(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12295732746678511,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1498S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P0L246S7O0.localLedger,P0L246S7O0.packet,P0L246S7O0.box),(P0L823S0O0.localLedger,P0L823S0O0.packet,P0L823S0O0.box),(P0L823S1O0.localLedger,P0L823S1O0.packet,P0L823S1O0.box),(P0L823S3O0.localLedger,P0L823S3O0.packet,P0L823S3O0.box),(P0L991S0O0.localLedger,P0L991S0O0.packet,P0L991S0O0.box),(P0L991S1O0.localLedger,P0L991S1O0.packet,P0L991S1O0.box),(P0L1203S0O0.localLedger,P0L1203S0O0.packet,P0L1203S0O0.box),(P0L1203S1O0.localLedger,P0L1203S1O0.packet,P0L1203S1O0.box),(P0L1203S2O0.localLedger,P0L1203S2O0.packet,P0L1203S2O0.box),(P0L1443S0O0.localLedger,P0L1443S0O0.packet,P0L1443S0O0.box),(P0L1443S1O0.localLedger,P0L1443S1O0.packet,P0L1443S1O0.box),(P0L1443S2O0.localLedger,P0L1443S2O0.packet,P0L1443S2O0.box),(P0L1443S3O0.localLedger,P0L1443S3O0.packet,P0L1443S3O0.box),(P0L1443S4O0.localLedger,P0L1443S4O0.packet,P0L1443S4O0.box),(P0L1443S5O0.localLedger,P0L1443S5O0.packet,P0L1443S5O0.box),(P0L1498S0O0.localLedger,P0L1498S0O0.packet,P0L1498S0O0.box)]
private theorem batchOK_Part0000Block0001 : CropRoute.batchPackets batchRows_Part0000Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L246S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S7O0
namespace FifthStrict.CloudRoute.Crop.P0L823S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L823S0O0
namespace FifthStrict.CloudRoute.Crop.P0L823S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L823S1O0
namespace FifthStrict.CloudRoute.Crop.P0L823S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L823S3O0
namespace FifthStrict.CloudRoute.Crop.P0L991S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L991S0O0
namespace FifthStrict.CloudRoute.Crop.P0L991S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L991S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1203S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1203S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1203S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1203S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S3O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S4O0
namespace FifthStrict.CloudRoute.Crop.P0L1443S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1443S5O0
namespace FifthStrict.CloudRoute.Crop.P0L1498S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1498S0O0
