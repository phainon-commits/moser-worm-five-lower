import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L27490S34O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,11,5,0] [0],.land 768 27490 34 0,.corner [1,72057594037927936,7,0,6,2,1,11,12,4,1,1,0] [0]],[0,1,2,-9,-1339841785844993,0,-7,-9996059308666344,-6,-15391725465042925]⟩
def localLedger : Ledger := fun key => if key = (768,27490,34,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-15391725465042925,-13598483966856393),(-10763603109415486,-9996059308666344),(-1359848396685640,0),(-2152720621883098,-1339841785844993)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27490S34O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,3,4,1,3,0] [0],.land 768 27491 0 0,.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-9,-4170546545423432,2,-7,-10107075561496818]⟩
def localLedger : Ledger := fun key => if key = (768,27491,0,0) then some [(70742377520284405,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10107075561496818),(-4079545190056918,-2719696793371279),(-4170546545423432,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 1 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-9052030607447629]⟩
def localLedger : Ledger := fun key => if key = (768,27491,1,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9052030607447629),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.corner [1,72057594037927936,6,9,6,2,1,12,0,1,2,0] [0],.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,7,0,9,6,2,10,1,12,1,6,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,5,0,6,2,1,12,0] [10,6,0,0,0]],[0,1,1,2,3,4,5,-9,-1076360310941549,4,5,-9,-1076360310941549,-1,71331897332953441,3,-1,71921417145622478,4,5,-9,-1076360310941549,3,-1,71331897332953441,3,-1,71921417145622478,-4,-12748578718927869,6,-4,-12578597669342164,-5,-8745427526400083,-8,-4079545190056918,-5,-8879972565267777,-2,345311230270888240,-3,1768559438007110,0,-1,73100456770960552]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27491S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.land 768 27491 3 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,9,6,2,1,12,0,1,2,0] [0],.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,8,0,9,6,2,1,8,5,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,9,0,9,6,2,1,11,8,5,12,2,1,6,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,12,0] [10,12,0,5,0,6,0,0,0],.corner [1,72057594037927936,8,0,9,6,2,1,11,5,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,6,2,1,12,1,4,0] [10,9,0,12,0,5,0,0,0]],[0,1,2,-9,-1313776392353653,3,0,0,4,5,6,-9,-1076360310941549,5,6,-9,-1076360310941549,-7,-9173648604016912,7,-7,-8986059898522071,-7,-9361237309511752,4,4,5,6,-9,-1076360310941549,-7,-9173648604016912,7,-7,-8986059898522071,-7,-9361237309511752,-1,71331897332953441,4,4,5,6,-9,-1076360310941549,-7,-9173648604016912,7,-7,-8986059898522071,-7,-9361237309511752,4,4,7,-7,-8986059898522071,-7,-9361237309511752,-1,71331897332953441,-4,-12748578718927869,4,4,7,-7,-8986059898522071,-7,-9361237309511752,4,4,7,-7,-8986059898522071,-7,-9361237309511752,-1,72510936958291515,4,4,7,-7,-8986059898522071,-7,-9361237309511752,8,-1,72510936958291515,-4,-12748578718927869,-1,71921417145622478,4,4,5,6,-9,-1076360310941549,-7,-9173648604016912,7,-7,-8986059898522071,-7,-9361237309511752,4,4,7,-7,-8986059898522071,-7,-9361237309511752,-1,71331897332953441,4,4,7,-7,-8986059898522071,-7,-9361237309511752,4,4,7,-7,-8986059898522071,-7,-9361237309511752,-1,71331897332953441,-4,-12408616619756459,4,4,7,-7,-8986059898522071,-7,-9361237309511752,4,-1,72510936958291515,4,-4,-12408616619756459,-1,71921417145622478,-4,-12578597669342164,-5,-8833554144052454,-2,345311230270888240,-8,-4079545190056918,9,-3,5305678314021330,10,9,-3,5305678314021330,-1,73100456770960552,-7,-10111592131491115,-5,-9056225800572518]⟩
def localLedger : Ledger := fun key => if key = (768,27491,3,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9056225800572518,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10111592131491115),(-5439393586742557,-2719696793371279),(-2152720621883098,-1313776392353653)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 4 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,1,4,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-9,-403601789965838,2,-7,-9235949689894096]⟩
def localLedger : Ledger := fun key => if key = (768,27491,4,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9235949689894096),(-5439393586742557,-2719696793371279),(-2152720621883098,-403601789965838)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 5 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-9000410708806678]⟩
def localLedger : Ledger := fun key => if key = (768,27491,5,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9000410708806678),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,5,0] [0],.land 768 27491 6 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,0,1,-9,-3732658311062467,2,-7,-9555180684152805,-6,-16148377760453234]⟩
def localLedger : Ledger := fun key => if key = (768,27491,6,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16148377760453234,-13598483966856393),(-10763603109415486,-9555180684152805),(-1359848396685640,0),(-3732658311062467,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 7 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-9,-341057960068737,2,-7,-9069763260764422]⟩
def localLedger : Ledger := fun key => if key = (768,27491,7,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9069763260764422),(-2719696793371279,-1359848396685640),(-2152720621883098,-341057960068737)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 8 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,11,5,1,1,0] [0]],[0,1,-9,-308583043587724,2,-7,-9000410708806678]⟩
def localLedger : Ledger := fun key => if key = (768,27491,8,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9000410708806678),(-1359848396685640,0),(-2152720621883098,-308583043587724)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 13 0,.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-1009412320896850]⟩
def localLedger : Ledger := fun key => if key = (768,27491,13,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1009412320896850)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 14 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-410468158101712]⟩
def localLedger : Ledger := fun key => if key = (768,27491,14,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-410468158101712)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 17 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-9072616020912384]⟩
def localLedger : Ledger := fun key => if key = (768,27491,17,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9072616020912384),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 21 0,.corner [1,72057594037927936,8,0,6,2,7,10,1,11,12,1,1,0] [0]],[0,1,-9,-339346592210337]⟩
def localLedger : Ledger := fun key => if key = (768,27491,21,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-339346592210337)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S21O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.corner [1,72057594037927936,5,9,6,2,1,5,0] [0],.land 768 27491 24 0,.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,2,-8,-4912138083103873,3,-7,-10059519711159607,-5,-9095649951422549]⟩
def localLedger : Ledger := fun key => if key = (768,27491,24,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9095649951422549,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10059519711159607),(-4912138083103873,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S24O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27491 25 0,.corner [1,72057594037927936,8,0,9,6,2,1,11,8,5,1,2,0] [0]],[0,1,-7,-9259684020218308]⟩
def localLedger : Ledger := fun key => if key = (768,27491,25,0) then some [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9259684020218308),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27491S25O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0100 : List (Ledger × CropRoute.Packet × Box) := [(P768L27490S34O0.localLedger,P768L27490S34O0.packet,P768L27490S34O0.box),(P768L27491S0O0.localLedger,P768L27491S0O0.packet,P768L27491S0O0.box),(P768L27491S1O0.localLedger,P768L27491S1O0.packet,P768L27491S1O0.box),(P768L27491S2O0.localLedger,P768L27491S2O0.packet,P768L27491S2O0.box),(P768L27491S3O0.localLedger,P768L27491S3O0.packet,P768L27491S3O0.box),(P768L27491S4O0.localLedger,P768L27491S4O0.packet,P768L27491S4O0.box),(P768L27491S5O0.localLedger,P768L27491S5O0.packet,P768L27491S5O0.box),(P768L27491S6O0.localLedger,P768L27491S6O0.packet,P768L27491S6O0.box),(P768L27491S7O0.localLedger,P768L27491S7O0.packet,P768L27491S7O0.box),(P768L27491S8O0.localLedger,P768L27491S8O0.packet,P768L27491S8O0.box),(P768L27491S13O0.localLedger,P768L27491S13O0.packet,P768L27491S13O0.box),(P768L27491S14O0.localLedger,P768L27491S14O0.packet,P768L27491S14O0.box),(P768L27491S17O0.localLedger,P768L27491S17O0.packet,P768L27491S17O0.box),(P768L27491S21O0.localLedger,P768L27491S21O0.packet,P768L27491S21O0.box),(P768L27491S24O0.localLedger,P768L27491S24O0.packet,P768L27491S24O0.box),(P768L27491S25O0.localLedger,P768L27491S25O0.packet,P768L27491S25O0.box)]
private theorem batchOK_Part0768Block0100 : CropRoute.batchPackets batchRows_Part0768Block0100 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L27490S34O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27490S34O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S0O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S21O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S24O0
namespace FifthStrict.CloudRoute.Crop.P768L27491S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0100 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0100 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27491S25O0
