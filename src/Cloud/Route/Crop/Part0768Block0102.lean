import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L27493S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,5,12,0,0] [0],.corner [2,66394298353719552,7,6,2,7,1,5,4,0,2,0,3,1,1,2,1,0,0,5663295684208384,6,2,1,8,5,0,6,0] [8,0,2,0,1,0,4,0,0],.corner [1,72057594037927936,6,9,6,2,1,5,0,0] [0]],[0,1,2,-4,-11898673470999344,2,-1,71921417145622478,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27493S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,16229863396154368,6,2,1,8,5,0,6,0,46522190456033280,6,6,2,1,11,12,0,0,9305540185740288,6,1,12,0,9,6,2,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27493S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 3 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,1,4,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-9,-853182089535397,2,-7,-9685530710039595]⟩
def localLedger : Ledger := fun key => if key = (768,27493,3,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9685530710039595),(-5439393586742557,-2719696793371279),(-2152720621883098,-853182089535397)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,5,0] [0],.corner [1,72057594037927936,7,0,9,6,2,10,1,5,1,3,0] [0],.land 768 27493 4 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,2,-9,-4158187226894047,3,-7,-9537614483878239,-6,-16116471378389179]⟩
def localLedger : Ledger := fun key => if key = (768,27493,4,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16116471378389179,-13598483966856393),(-10763603109415486,-9537614483878239),(-2719696793371279,-1359848396685640),(-4158187226894047,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,5,0] [0],.corner [1,72057594037927936,6,0,6,2,10,1,4,0] [0],.land 768 27493 5 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,2,-9,-3112125693093566,3,-7,-10022330066300692,-6,-15144596740530448]⟩
def localLedger : Ledger := fun key => if key = (768,27493,5,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-15144596740530448,-13598483966856393),(-10763603109415486,-10022330066300692),(-1359848396685640,0),(-3112125693093566,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.land 768 27493 6 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,2,-9,-803481805199617,3,-7,-9537614483878239,-6,-16116471378389179]⟩
def localLedger : Ledger := fun key => if key = (768,27493,6,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16116471378389179,-13598483966856393),(-10763603109415486,-9537614483878239),(-2719696793371279,-1359848396685640),(-2152720621883098,-803481805199617)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,10,1,11,12,5,1,1,0] [0],.land 768 27493 7 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,11,5,1,1,0] [0]],[0,1,2,-9,-841297630550721,3,-7,-9537614483878239,-6,-16116471378389179]⟩
def localLedger : Ledger := fun key => if key = (768,27493,7,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16116471378389179,-13598483966856393),(-10763603109415486,-9537614483878239),(-1359848396685640,0),(-2152720621883098,-841297630550721)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 8 0,.corner [1,72057594037927936,9,0,9,6,2,10,1,8,5,12,2,0,4,1,1,9,1,0,2,2,5,1,1,5,1,0,0] [0]],[0,1,-7,-8677945769727547]⟩
def localLedger : Ledger := fun key => if key = (768,27493,8,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677945769727547),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 10 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,1,6,0] [0]],[0,1,-7,-8751457486013160]⟩
def localLedger : Ledger := fun key => if key = (768,27493,10,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8751457486013160),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0],.land 768 27493 12 0,.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,2,1,8,5,0,6,0] [0]],[0,1,2,-9,-1448477976344394,3,-7,-9032180181442060,-7,-10608937248420597]⟩
def localLedger : Ledger := fun key => if key = (768,27493,12,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10608937248420597,-9032180181442060),(-5439393586742557,-2719696793371279),(-2152720621883098,-1448477976344394)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 13 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-698658182000762]⟩
def localLedger : Ledger := fun key => if key = (768,27493,13,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-698658182000762)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 14 0,.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-7,-8808398117397871]⟩
def localLedger : Ledger := fun key => if key = (768,27493,14,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8808398117397871),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,5,4,1,1,0] [0],.land 768 27493 16 0,.corner [1,72057594037927936,6,0,6,2,10,1,12,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,12,4,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,2,-9,-2232479731571798,-9,-3681201983159983,3,-8,-539936919613418,4,-7,-9657044181388581]⟩
def localLedger : Ledger := fun key => if key = (768,27493,16,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9657044181388581),(-2719696793371279,-539936919613418),(-3681201983159983,-2232479731571798)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S16O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 17 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-8691230307764379]⟩
def localLedger : Ledger := fun key => if key = (768,27493,17,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8691230307764379),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 18 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-8677977475068924]⟩
def localLedger : Ledger := fun key => if key = (768,27493,18,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677977475068924),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S18O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27493 20 0,.corner [1,72057594037927936,7,0,6,2,7,10,1,12,0] [0]],[0,1,-9,-639298577184198]⟩
def localLedger : Ledger := fun key => if key = (768,27493,20,0) then some [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-639298577184198)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27493S20O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0102 : List (Ledger × CropRoute.Packet × Box) := [(P768L27493S1O0.localLedger,P768L27493S1O0.packet,P768L27493S1O0.box),(P768L27493S2O0.localLedger,P768L27493S2O0.packet,P768L27493S2O0.box),(P768L27493S3O0.localLedger,P768L27493S3O0.packet,P768L27493S3O0.box),(P768L27493S4O0.localLedger,P768L27493S4O0.packet,P768L27493S4O0.box),(P768L27493S5O0.localLedger,P768L27493S5O0.packet,P768L27493S5O0.box),(P768L27493S6O0.localLedger,P768L27493S6O0.packet,P768L27493S6O0.box),(P768L27493S7O0.localLedger,P768L27493S7O0.packet,P768L27493S7O0.box),(P768L27493S8O0.localLedger,P768L27493S8O0.packet,P768L27493S8O0.box),(P768L27493S10O0.localLedger,P768L27493S10O0.packet,P768L27493S10O0.box),(P768L27493S12O0.localLedger,P768L27493S12O0.packet,P768L27493S12O0.box),(P768L27493S13O0.localLedger,P768L27493S13O0.packet,P768L27493S13O0.box),(P768L27493S14O0.localLedger,P768L27493S14O0.packet,P768L27493S14O0.box),(P768L27493S16O0.localLedger,P768L27493S16O0.packet,P768L27493S16O0.box),(P768L27493S17O0.localLedger,P768L27493S17O0.packet,P768L27493S17O0.box),(P768L27493S18O0.localLedger,P768L27493S18O0.packet,P768L27493S18O0.box),(P768L27493S20O0.localLedger,P768L27493S20O0.packet,P768L27493S20O0.box)]
private theorem batchOK_Part0768Block0102 : CropRoute.batchPackets batchRows_Part0768Block0102 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L27493S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S5O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S16O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S18O0
namespace FifthStrict.CloudRoute.Crop.P768L27493S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0102 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0102 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27493S20O0
