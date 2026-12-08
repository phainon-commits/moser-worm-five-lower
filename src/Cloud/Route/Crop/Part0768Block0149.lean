import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L27682S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,6,2,7,1,8,5,4,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0],.land 768 27682 0 0],[0,1,2,-6,-15629205677713724,-5,-8830735250973690]⟩
def localLedger : Ledger := fun key => if key = (768,27682,0,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-8830735250973690,-8610882487532389),(-15629205677713724,-14958332363542032),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27682S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27682S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,6,2,7,1,8,5,4,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0],.land 768 27682 1 0,.corner [1,72057594037927936,8,6,2,7,1,8,5,4,0,0] [6,2,0,0,0]],[0,1,2,3,-9,-876370223296802,0,-7,-9368541427531406,-6,-15674877221966844,-5,-8852492320917502]⟩
def localLedger : Ledger := fun key => if key = (768,27682,1,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-8852492320917502,-8610882487532389),(-15674877221966844,-14958332363542032),(-9687242798473938,-9368541427531406),(-2719696793371279,-1359848396685640),(-2152720621883098,-876370223296802)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27682S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 27684 0 0,.corner [4,20834997589964032,11,9,6,2,7,10,1,11,3,5,4,0,2,1,7,1,1,2,1,2,2,6,1,1,10,1,0,0,2,1,5,1,1,4,1,0,0,20476364728712448,8,7,1,8,12,0,9,6,2,2,2,6,1,1,12,1,0,0,16390282965947904,9,6,2,7,10,1,11,5,4,0,2,1,6,1,1,7,1,2,2,5,1,1,1,1,0,0,0,14355948753303552,10,4,0,9,6,2,7,10,1,8,5,2,3,8,1,1,2,1,2,2,5,1,1,10,1,0,0,2,1,5,1,1,4,1,0,0] [12,0,8,0,0]],[0,1,-7,-9252986266852483]⟩
def localLedger : Ledger := fun key => if key = (768,27684,0,0) then some [(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9252986266852483),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27684S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27684 1 0,.corner [4,20834997589964032,11,9,6,2,7,10,1,11,3,5,4,0,2,1,7,1,1,2,1,2,2,6,1,1,10,1,0,0,2,1,5,1,1,4,1,0,0,20476364728712448,8,7,1,8,12,0,9,6,2,2,2,6,1,1,12,1,0,0,16390282965947904,9,6,2,7,10,1,11,5,4,0,2,1,6,1,1,7,1,2,2,5,1,1,1,1,0,0,0,14355948753303552,10,4,0,9,6,2,7,10,1,8,5,2,3,8,1,1,2,1,2,2,5,1,1,10,1,0,0,2,1,5,1,1,4,1,0,0] [4,12,0,8,0,5,1,0,0,0,0]],[0,1,-7,-9120362823873796]⟩
def localLedger : Ledger := fun key => if key = (768,27684,1,0) then some [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9120362823873796),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27684S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,10,1,3,5,4,1,1,0] [0],.land 768 27684 2 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,5,4,1,1,0] [0]],[0,1,-9,-3393845665623951,2,-7,-9839234602154078]⟩
def localLedger : Ledger := fun key => if key = (768,27684,2,0) then some [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9839234602154078),(-1359848396685640,0),(-3393845665623951,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27684S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27684 3 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,8,5,1,1,0] [0]],[0,1,-9,-573812635722529,2,-7,-9120362823873796]⟩
def localLedger : Ledger := fun key => if key = (768,27684,3,0) then some [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9120362823873796),(-2719696793371279,-1359848396685640),(-2152720621883098,-573812635722529)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27684S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27684 4 0,.corner [1,72057594037927936,7,0,6,2,1,11,12,4,1,1,0] [0],.corner [1,72057594037927936,8,0,6,2,10,1,11,8,5,1,1,0] [0]],[0,1,-9,-598592521736232,2,-7,-9120362823873796]⟩
def localLedger : Ledger := fun key => if key = (768,27684,4,0) then some [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9120362823873796),(-1359848396685640,0),(-2152720621883098,-598592521736232)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27684S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(72510936958291515,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 0 0,.corner [1,72057594037927936,9,0,9,6,2,10,1,8,5,4,1,6,0] [0]],[0,1,-7,-8668578282502616]⟩
def localLedger : Ledger := fun key => if key = (768,27686,0,0) then some [(72510936958291515,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8668578282502616),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 2 0,.corner [1,72057594037927936,7,9,6,2,1,11,12,0,1,2,0] [0],.corner [1,72057594037927936,9,9,6,2,1,11,8,5,12,0,2,0,5,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0]],[0,1,-9,-618646870732928,2,-7,-9223281244286288]⟩
def localLedger : Ledger := fun key => if key = (768,27686,2,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9223281244286288),(-5439393586742557,-4079545190056918),(-2152720621883098,-618646870732928)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 3 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,9,0,9,6,2,1,11,8,5,12,2,1,6,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0]],[0,1,-9,-484694685720181,2,-7,-9065518347899648]⟩
def localLedger : Ledger := fun key => if key = (768,27686,3,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-4079545190056918,-2719696793371279),(-2152720621883098,-484694685720181)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,5,4,1,1,0] [0],.land 768 27686 6 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-9,-4271645511586466,2,-7,-9065518347899648]⟩
def localLedger : Ledger := fun key => if key = (768,27686,6,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-2719696793371279,-1359848396685640),(-4271645511586466,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,4,0] [0],.land 768 27686 8 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,5,4,1,1,0] [0]],[0,1,-9,-3197072228977058,2,-7,-9806383545032187]⟩
def localLedger : Ledger := fun key => if key = (768,27686,8,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9806383545032187),(-1359848396685640,0),(-3197072228977058,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,10,1,8,5,4,1,1,0] [0],.land 768 27686 9 0],[0,1,-9,-4300656619522076,0,-7,-9003231763613263]⟩
def localLedger : Ledger := fun key => if key = (768,27686,9,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9003231763613263),(-1359848396685640,0),(-4300656619522076,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S9O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 10 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,8,5,1,1,0] [0]],[0,1,-9,-521010271963416,2,-7,-9065518347899648]⟩
def localLedger : Ledger := fun key => if key = (768,27686,10,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-2719696793371279,-1359848396685640),(-2152720621883098,-521010271963416)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 12 0,.corner [1,72057594037927936,7,0,6,2,1,11,12,4,1,1,0] [0],.corner [1,72057594037927936,8,0,6,2,10,1,11,8,5,1,1,0] [0]],[0,1,-9,-557325137630711,2,-7,-9065518347899648]⟩
def localLedger : Ledger := fun key => if key = (768,27686,12,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-1359848396685640,0),(-2152720621883098,-557325137630711)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27686 14 0,.corner [1,72057594037927936,7,9,6,2,7,1,12,0,2,1,4,1,1,2,1,0,0] [0]],[0,1,-9,-564159079849268]⟩
def localLedger : Ledger := fun key => if key = (768,27686,14,0) then some [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-564159079849268)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27686S14O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0149 : List (Ledger × CropRoute.Packet × Box) := [(P768L27682S0O0.localLedger,P768L27682S0O0.packet,P768L27682S0O0.box),(P768L27682S1O0.localLedger,P768L27682S1O0.packet,P768L27682S1O0.box),(P768L27684S0O0.localLedger,P768L27684S0O0.packet,P768L27684S0O0.box),(P768L27684S1O0.localLedger,P768L27684S1O0.packet,P768L27684S1O0.box),(P768L27684S2O0.localLedger,P768L27684S2O0.packet,P768L27684S2O0.box),(P768L27684S3O0.localLedger,P768L27684S3O0.packet,P768L27684S3O0.box),(P768L27684S4O0.localLedger,P768L27684S4O0.packet,P768L27684S4O0.box),(P768L27686S0O0.localLedger,P768L27686S0O0.packet,P768L27686S0O0.box),(P768L27686S2O0.localLedger,P768L27686S2O0.packet,P768L27686S2O0.box),(P768L27686S3O0.localLedger,P768L27686S3O0.packet,P768L27686S3O0.box),(P768L27686S6O0.localLedger,P768L27686S6O0.packet,P768L27686S6O0.box),(P768L27686S8O0.localLedger,P768L27686S8O0.packet,P768L27686S8O0.box),(P768L27686S9O0.localLedger,P768L27686S9O0.packet,P768L27686S9O0.box),(P768L27686S10O0.localLedger,P768L27686S10O0.packet,P768L27686S10O0.box),(P768L27686S12O0.localLedger,P768L27686S12O0.packet,P768L27686S12O0.box),(P768L27686S14O0.localLedger,P768L27686S14O0.packet,P768L27686S14O0.box)]
private theorem batchOK_Part0768Block0149 : CropRoute.batchPackets batchRows_Part0768Block0149 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L27682S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27682S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27682S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27682S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27684S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27684S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27684S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27684S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27684S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27684S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S9O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27686S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0149 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0149 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27686S14O0
