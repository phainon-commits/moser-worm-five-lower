import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P784L10590S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,7,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L10590S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10709S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [0],.corner [1,72057594037927936,7,0,6,2,7,10,1,12,1,3,0] [0],.land 784 10709 6 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,1,2,0,-9,-1372965941248288,3,-7,-9102306631959772,-7,-10379755908855146,-5,-9343564824285980]⟩
def localLedger : Ledger := fun key => if key = (784,10709,6,0) then some [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9343564824285980,-8610882487532389),(-2719696793371279,-2039772595028460),(-10379755908855146,-9102306631959772),(1359848396685639,2719696793371278),(-2152720621883098,-1372965941248288)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10709S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10711S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 784 10711 5 0,.corner [1,72057594037927936,6,0,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-427437721497644]⟩
def localLedger : Ledger := fun key => if key = (784,10711,5,0) then some [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-427437721497644)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10711S5O0
namespace FifthStrict.CloudRoute.Crop.P784L10711S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 784 10711 6 0,.corner [1,72057594037927936,7,0,2,7,10,1,11,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-561434582218694]⟩
def localLedger : Ledger := fun key => if key = (784,10711,6,0) then some [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-561434582218694)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10711S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10714S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,-1019886297514230),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,51830556745105664,6,2,7,1,5,4,0,0,20227037292822272,5,0,2,7,1,4,0] [0],.corner [1,72057594037927936,6,0,2,7,1,11,12,1,1,0] [0],.land 784 10714 0 0,.corner [1,72057594037927936,8,0,2,7,10,1,11,8,12,2,1,5,1,1,7,1,0,0] [0]],[0,1,2,1,-9,-1614056959956328,3,-7,-9918548395911625,-7,-10710090978355100,-5,-9192183348427340]⟩
def localLedger : Ledger := fun key => if key = (784,10714,0,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-9192183348427340,-8610882487532389),(-1359848396685640,-1019886297514230),(-10710090978355100,-9918548395911625),(0,1359848396685639),(-2152720621883098,-1614056959956328)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10714S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10726S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,7,1,0] [0],.corner [4,24019198012642560,5,0,6,2,1,8,0,18794793828060160,5,0,2,7,1,5,0,24019198012642816,5,0,6,2,7,1,0,5224404184582400,5,0,2,7,1,8,0] [0],.corner [1,72057594037927936,5,0,9,2,7,1,0] [0],.land 784 10726 3 0],[0,1,2,3,-7,-12543649781269764,2,-6,-287568166862503,-5,-13887152092891884,-4,-7434521368160944]⟩
def localLedger : Ledger := fun key => if key = (784,10726,3,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-7434521368160944,-5439393586742557),(-13887152092891884,-12916323731298583),(-2719696793371279,-287568166862503),(-12543649781269764,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10726S3O0
namespace FifthStrict.CloudRoute.Crop.P784L10772S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,1,4,0] [0],.land 784 10772 0 0],[0,1,-9,-3862047088644792]⟩
def localLedger : Ledger := fun key => if key = (784,10772,0,0) then some [(66026219018932111,70742377520284405),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3862047088644792,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10772S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10772S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10772 1 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-8907689879102434]⟩
def localLedger : Ledger := fun key => if key = (784,10772,1,0) then some [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-8907689879102434),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10772S1O0
namespace FifthStrict.CloudRoute.Crop.P784L10774S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10774 4 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-9066412582641659]⟩
def localLedger : Ledger := fun key => if key = (784,10774,4,0) then some [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9066412582641659),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10774S4O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,1,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,10,11,1,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,9,0,6,2,7,10,11,1,5,12,2,2,7,1,1,7,1,2,2,5,1,1,11,1,0,0,0] [0]],[0,1,2,-3,5305678314021330,-1,73100456770960552]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L10791S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,1,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,8,0,6,2,7,10,11,1,12,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,9,0,6,2,7,10,11,1,5,12,2,2,7,1,1,7,1,2,2,5,1,1,11,1,0,0,0] [0]],[0,1,2,-3,5305678314021330,-1,73100456770960552]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L10791S1O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10791 5 0,.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [0]],[0,1,-9,-2617163520798919]⟩
def localLedger : Ledger := fun key => if key = (784,10791,5,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2617163520798919)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10791S5O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10791 6 0,.corner [1,72057594037927936,7,0,6,2,7,10,1,12,1,6,0] [0]],[0,1,-9,-2248734483634874]⟩
def localLedger : Ledger := fun key => if key = (784,10791,6,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2248734483634874)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10791S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,5,0] [0],.land 784 10792 8 0,.corner [1,72057594037927936,7,0,6,2,10,11,1,12,2,0,3,1,1,6,1,0,0] [0]],[0,1,-9,-3898567318455094,2,-8,4637665663381823]⟩
def localLedger : Ledger := fun key => if key = (784,10792,8,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(2719696793371278,4637665663381823),(-3898567318455094,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10792S8O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10792 10 0,.corner [1,72057594037927936,7,0,6,2,7,10,1,12,1,6,0] [0]],[0,1,-9,-2228157717081403]⟩
def localLedger : Ledger := fun key => if key = (784,10792,10,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2228157717081403)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10792S10O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 10792 11 0,.corner [1,72057594037927936,7,0,6,2,7,10,1,12,0] [0]],[0,1,-9,-2207585273983575]⟩
def localLedger : Ledger := fun key => if key = (784,10792,11,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2207585273983575)] else (none)
end FifthStrict.CloudRoute.Crop.P784L10792S11O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0784Block0013 : List (Ledger × CropRoute.Packet × Box) := [(P784L10590S6O0.localLedger,P784L10590S6O0.packet,P784L10590S6O0.box),(P784L10709S6O0.localLedger,P784L10709S6O0.packet,P784L10709S6O0.box),(P784L10711S5O0.localLedger,P784L10711S5O0.packet,P784L10711S5O0.box),(P784L10711S6O0.localLedger,P784L10711S6O0.packet,P784L10711S6O0.box),(P784L10714S0O0.localLedger,P784L10714S0O0.packet,P784L10714S0O0.box),(P784L10726S3O0.localLedger,P784L10726S3O0.packet,P784L10726S3O0.box),(P784L10772S0O0.localLedger,P784L10772S0O0.packet,P784L10772S0O0.box),(P784L10772S1O0.localLedger,P784L10772S1O0.packet,P784L10772S1O0.box),(P784L10774S4O0.localLedger,P784L10774S4O0.packet,P784L10774S4O0.box),(P784L10791S0O0.localLedger,P784L10791S0O0.packet,P784L10791S0O0.box),(P784L10791S1O0.localLedger,P784L10791S1O0.packet,P784L10791S1O0.box),(P784L10791S5O0.localLedger,P784L10791S5O0.packet,P784L10791S5O0.box),(P784L10791S6O0.localLedger,P784L10791S6O0.packet,P784L10791S6O0.box),(P784L10792S8O0.localLedger,P784L10792S8O0.packet,P784L10792S8O0.box),(P784L10792S10O0.localLedger,P784L10792S10O0.packet,P784L10792S10O0.box),(P784L10792S11O0.localLedger,P784L10792S11O0.packet,P784L10792S11O0.box)]
private theorem batchOK_Part0784Block0013 : CropRoute.batchPackets batchRows_Part0784Block0013 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P784L10590S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10590S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10709S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10709S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10711S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10711S5O0
namespace FifthStrict.CloudRoute.Crop.P784L10711S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10711S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10714S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10714S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10726S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10726S3O0
namespace FifthStrict.CloudRoute.Crop.P784L10772S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10772S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10772S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10772S1O0
namespace FifthStrict.CloudRoute.Crop.P784L10774S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10774S4O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10791S0O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10791S1O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10791S5O0
namespace FifthStrict.CloudRoute.Crop.P784L10791S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10791S6O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10792S8O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10792S10O0
namespace FifthStrict.CloudRoute.Crop.P784L10792S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0013 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0013 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L10792S11O0
