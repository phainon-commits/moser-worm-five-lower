import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L27584S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27584 26 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,9,0,6,2,10,1,11,8,5,12,2,1,5,1,1,2,1,0,2,1,4,1,1,5,1,0,0] [0]],[0,1,-9,-554684226809221,2,-7,-9132639276170038]⟩
def localLedger : Ledger := fun key => if key = (768,27584,26,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9132639276170038),(-1359848396685640,0),(-2152720621883098,-554684226809221)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27584S26O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27586 0 0,.corner [1,72057594037927936,7,9,6,2,7,1,12,0,0] [0],.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,0] [0]],[0,1,-9,-2273705322272778,2,-7,-10246882426025146]⟩
def localLedger : Ledger := fun key => if key = (768,27586,0,0) then some [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27586S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346195509989891795,346416579919642684),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,7,1,12,0,0] [0],.corner [1,72057594037927936,8,9,6,2,7,1,5,12,0,0] [0]],[0,1,-3,4421398595017775]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27586S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,2,1,12,0,0] [10,9,0,12,0,5,0,2,0,6,0,0,0],.corner [1,72057594037927936,7,9,6,2,1,5,12,0,0] [0]],[0,1,-3,4421398595017775]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27586S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67977082752647168,7,6,2,7,1,5,4,0,0,4080511285280768,6,2,1,5,4,0,6,0] [0],.corner [1,72057594037927936,6,0,9,6,2,1,12,1,3,0] [0],.corner [1,72057594037927936,7,0,9,6,2,7,1,12,1,6,0] [0],.corner [1,72057594037927936,7,0,9,6,2,7,1,12,0] [0],.land 768 27586 5 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,3,4,5,-9,-1788789419738899,-8,-3913997011066436,-7,-10677811337953929,-6,-13056406576412076,-5,-9459472346599749]⟩
def localLedger : Ledger := fun key => if key = (768,27586,5,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9459472346599749,-9149062643003164),(-13056406576412076,-12238635570170754),(-10677811337953929,-10225422953944712),(-3913997011066436,-2719696793371279),(-2152720621883098,-1788789419738899)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27586S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67977082752647168,7,6,2,7,1,5,4,0,0,4080511285280768,6,2,1,5,4,0,6,0] [0],.corner [1,72057594037927936,6,0,6,2,10,1,12,0] [0],.corner [1,72057594037927936,7,0,6,2,7,10,1,12,0] [0],.land 768 27586 10 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,11,12,1,1,0] [0]],[0,1,2,3,4,-9,-1786748748675745,5,-8,-1635322597108801,-7,-10670795090022456,-6,-13047898015708078,-5,-9455305976512476]⟩
def localLedger : Ledger := fun key => if key = (768,27586,10,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9455305976512476,-9149062643003164),(-13047898015708078,-12238635570170754),(-10670795090022456,-10225422953944712),(-2719696793371279,-1635322597108801),(-2152720621883098,-1786748748675745)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27586S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27587S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,5,4,1,1,0] [0],.land 768 27587 3 0],[0,1,-9,-4142473627362196]⟩
def localLedger : Ledger := fun key => if key = (768,27587,3,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4142473627362196,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27587S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,1,3,0] [0],.land 768 27588 1 0],[0,1,-9,-3769001279191436]⟩
def localLedger : Ledger := fun key => if key = (768,27588,1,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3769001279191436,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0],.land 768 27588 2 0],[0,0,1,-9,-2943216207485200,0,-8,-48971782060056,-6,-13517298477093710]⟩
def localLedger : Ledger := fun key => if key = (768,27588,2,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13517298477093710,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,-48971782060056),(-2943216207485200,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,10,1,8,5,4,1,1,0] [0],.land 768 27588 4 0],[0,1,-9,-3774164205804254]⟩
def localLedger : Ledger := fun key => if key = (768,27588,4,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3774164205804254,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27588 5 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-835651197481909]⟩
def localLedger : Ledger := fun key => if key = (768,27588,5,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-835651197481909)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27588 6 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-812439284714472]⟩
def localLedger : Ledger := fun key => if key = (768,27588,6,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-812439284714472)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27588 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-212227628840207]⟩
def localLedger : Ledger := fun key => if key = (768,27588,7,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-212227628840207)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27588 8 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-171151197358886]⟩
def localLedger : Ledger := fun key => if key = (768,27588,8,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-171151197358886)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27588S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27590S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27590 1 0,.corner [1,72057594037927936,8,0,6,2,10,1,11,8,5,1,1,0] [0]],[0,1,-7,-8777262751590023]⟩
def localLedger : Ledger := fun key => if key = (768,27590,1,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8777262751590023),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27590S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27590S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27590 4 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,5,0] [0]],[0,1,-9,-1238433692603536,2,-7,-9865006000661743]⟩
def localLedger : Ledger := fun key => if key = (768,27590,4,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9865006000661743),(-2719696793371279,-1359848396685640),(-2152720621883098,-1238433692603536)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27590S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0135 : List (Ledger × CropRoute.Packet × Box) := [(P768L27584S26O0.localLedger,P768L27584S26O0.packet,P768L27584S26O0.box),(P768L27586S0O0.localLedger,P768L27586S0O0.packet,P768L27586S0O0.box),(P768L27586S1O0.localLedger,P768L27586S1O0.packet,P768L27586S1O0.box),(P768L27586S2O0.localLedger,P768L27586S2O0.packet,P768L27586S2O0.box),(P768L27586S5O0.localLedger,P768L27586S5O0.packet,P768L27586S5O0.box),(P768L27586S10O0.localLedger,P768L27586S10O0.packet,P768L27586S10O0.box),(P768L27587S3O0.localLedger,P768L27587S3O0.packet,P768L27587S3O0.box),(P768L27588S1O0.localLedger,P768L27588S1O0.packet,P768L27588S1O0.box),(P768L27588S2O0.localLedger,P768L27588S2O0.packet,P768L27588S2O0.box),(P768L27588S4O0.localLedger,P768L27588S4O0.packet,P768L27588S4O0.box),(P768L27588S5O0.localLedger,P768L27588S5O0.packet,P768L27588S5O0.box),(P768L27588S6O0.localLedger,P768L27588S6O0.packet,P768L27588S6O0.box),(P768L27588S7O0.localLedger,P768L27588S7O0.packet,P768L27588S7O0.box),(P768L27588S8O0.localLedger,P768L27588S8O0.packet,P768L27588S8O0.box),(P768L27590S1O0.localLedger,P768L27590S1O0.packet,P768L27590S1O0.box),(P768L27590S4O0.localLedger,P768L27590S4O0.packet,P768L27590S4O0.box)]
private theorem batchOK_Part0768Block0135 : CropRoute.batchPackets batchRows_Part0768Block0135 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L27584S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27584S26O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27586S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27586S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27586S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27586S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27586S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27586S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27587S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27587S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27588S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27588S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27590S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27590S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27590S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0135 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0135 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27590S4O0
