import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L2089S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,5,12,0,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,9,6,2,1,12,0,0] [5,0,10,2,0,12,0,6,0,0,0],.corner [3,29869534214422016,5,9,2,1,4,0,0,30495677338075904,7,9,6,2,1,11,12,0,0,11692382485430016,7,9,6,2,1,11,5,0,0] [0]],[0,1,2,-3,5305678314021330,-2,344869090411386463]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L2089S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2089S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 2089 1 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-8668099820078205]⟩
def localLedger : Ledger := fun key => if key = (768,2089,1,0) then some [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8668099820078205),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2089S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59669964611386624,6,2,1,4,12,0,9,0,12387629426541312,6,9,6,2,7,1,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L2147S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,4374665718402048,6,6,2,1,8,12,9,0,57667120769010432,6,2,1,4,12,0,9,0,10015807550515456,5,9,6,2,1,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L2147S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,57232872286725888,6,2,1,4,12,0,9,0,13804820142613504,5,9,2,1,12,0,0,1019901608588544,5,9,2,10,1,12,0] [0],.land 768 2147 4 0,.corner [1,72057594037927936,6,9,2,1,8,5,12,1,1,0] [0]],[0,1,2,-7,-6065161188918313,-5,-10252275216362946]⟩
def localLedger : Ledger := fun key => if key = (768,2147,4,0) then some [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10252275216362946,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-6065161188918313),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2147S4O0
namespace FifthStrict.CloudRoute.Crop.P768L2246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63078619955586927,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-19037877553598949,-17678029156913310),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5779355685913967,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2246 0 0,.corner [1,72057594037927936,7,9,6,2,1,8,5,4,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,-4983649480578993]⟩
def localLedger : Ledger := fun key => if key = (768,2246,0,0) then some [(63078619955586927,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-19037877553598949,-17678029156913310),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-6458161865649292,-4983649480578993),(-5779355685913967,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2246S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2356 0 0,.corner [1,72057594037927936,7,9,2,1,8,5,12,0,1,1,0] [0]],[0,1,-7,-4883232179255557]⟩
def localLedger : Ledger := fun key => if key = (768,2356,0,0) then some [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4883232179255557),(-6119317785085377,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2356S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2356 1 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-5589315175745988]⟩
def localLedger : Ledger := fun key => if key = (768,2356,1,0) then some [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5589315175745988),(-6119317785085377,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2356S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2356 2 0,.corner [1,72057594037927936,7,9,2,1,8,5,12,0,1,1,0] [0]],[0,1,-7,-4479014296860695]⟩
def localLedger : Ledger := fun key => if key = (768,2356,2,0) then some [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4479014296860695),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2356S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2392S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2392 0 0,.corner [1,72057594037927936,7,9,2,1,8,5,12,0,1,1,0] [0]],[0,1,-7,-4523190646037527]⟩
def localLedger : Ledger := fun key => if key = (768,2392,0,0) then some [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4523190646037527),(-6119317785085377,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2392S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2392S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 768 2392 1 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,-7,-5948154067719525,-5,-8558226400689173]⟩
def localLedger : Ledger := fun key => if key = (768,2392,1,0) then some [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8558226400689173,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5948154067719525),(-6119317785085377,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2392S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 2417 0 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,-4714994270423624]⟩
def localLedger : Ledger := fun key => if key = (768,2417,0,0) then some [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4714994270423624),(-6119317785085377,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2417S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,54982120226978560,4,9,2,1,4,0,316857354648064,5,9,2,10,1,4,0,16758616456301312,5,9,2,1,12,4,0] [0],.land 768 2768 0 0,.corner [1,72057594037927936,8,9,6,2,10,1,8,5,4,1,5,0] [0]],[0,1,2,-7,-8953356379323971,-5,-11551104701985312]⟩
def localLedger : Ledger := fun key => if key = (768,2768,0,0) then some [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11551104701985312,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8953356379323971),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2768S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,10,1,8,5,4,2,0,4,1,1,6,1,0,0] [0],.corner [3,54982120226978560,4,9,2,1,4,0,316857354648064,5,9,2,10,1,4,0,16758616456301312,5,9,2,1,12,4,0] [0],.corner [1,72057594037927936,7,9,6,2,10,1,8,4,2,0,3,1,1,6,1,0,0] [0]],[0,1,-3,3537118876014220,2,-2,350174768725407793]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L2768S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,54982120226978560,4,9,2,1,4,0,316857354648064,5,9,2,10,1,4,0,16758616456301312,5,9,2,1,12,4,0] [0],.land 768 2768 2 0],[0,1,-5,-11676814939392000]⟩
def localLedger : Ledger := fun key => if key = (768,2768,2,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11676814939392000,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2768S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2779S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,54982120226978560,4,9,2,1,4,0,316857354648064,5,9,2,10,1,4,0,16758616456301312,5,9,2,1,12,4,0] [0],.corner [1,72057594037927936,8,9,6,2,7,10,1,0,4,2,0,4,1,1,6,1,0,0] [0],.land 768 2779 0 0,.corner [1,72057594037927936,8,9,6,2,10,1,8,0,4,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,-7,-14673804847003942,-7,-17190025046042951,-5,-11521856524565317]⟩
def localLedger : Ledger := fun key => if key = (768,2779,0,0) then some [(73100456770960552,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11521856524565317,-10763603109415486),(-19037877553598949,-16318180760227671),(-17190025046042951,-14673804847003942),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P768L2779S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P768L2089S0O0.localLedger,P768L2089S0O0.packet,P768L2089S0O0.box),(P768L2089S1O0.localLedger,P768L2089S1O0.packet,P768L2089S1O0.box),(P768L2147S1O0.localLedger,P768L2147S1O0.packet,P768L2147S1O0.box),(P768L2147S2O0.localLedger,P768L2147S2O0.packet,P768L2147S2O0.box),(P768L2147S4O0.localLedger,P768L2147S4O0.packet,P768L2147S4O0.box),(P768L2246S0O0.localLedger,P768L2246S0O0.packet,P768L2246S0O0.box),(P768L2356S0O0.localLedger,P768L2356S0O0.packet,P768L2356S0O0.box),(P768L2356S1O0.localLedger,P768L2356S1O0.packet,P768L2356S1O0.box),(P768L2356S2O0.localLedger,P768L2356S2O0.packet,P768L2356S2O0.box),(P768L2392S0O0.localLedger,P768L2392S0O0.packet,P768L2392S0O0.box),(P768L2392S1O0.localLedger,P768L2392S1O0.packet,P768L2392S1O0.box),(P768L2417S0O0.localLedger,P768L2417S0O0.packet,P768L2417S0O0.box),(P768L2768S0O0.localLedger,P768L2768S0O0.packet,P768L2768S0O0.box),(P768L2768S1O0.localLedger,P768L2768S1O0.packet,P768L2768S1O0.box),(P768L2768S2O0.localLedger,P768L2768S2O0.packet,P768L2768S2O0.box),(P768L2779S0O0.localLedger,P768L2779S0O0.packet,P768L2779S0O0.box)]
private theorem batchOK_Part0768Block0004 : CropRoute.batchPackets batchRows_Part0768Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L2089S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2089S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2089S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2089S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2147S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2147S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2147S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2147S4O0
namespace FifthStrict.CloudRoute.Crop.P768L2246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2246S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2356S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2356S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2356S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2356S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2392S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2392S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2392S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2392S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2417S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2768S0O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2768S1O0
namespace FifthStrict.CloudRoute.Crop.P768L2768S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2768S2O0
namespace FifthStrict.CloudRoute.Crop.P768L2779S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L2779S0O0
