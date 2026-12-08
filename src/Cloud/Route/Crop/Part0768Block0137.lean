import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L27593S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,1,3,0] [0],.corner [1,72057594037927936,8,0,9,6,2,1,8,5,12,1,3,0] [0],.corner [2,26558708977011200,7,6,2,1,11,5,12,0,0,45498885060916736,7,2,1,11,12,0,9,6,0] [0]],[0,1,-7,-9687242798473938,2,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L27593S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,59590467218132224,7,6,2,7,1,5,4,0,2,0,3,1,1,2,1,0,0,5054599364107776,6,2,1,5,4,0,6,2,1,4,1,1,5,1,0,0,7412527455687936,8,6,2,7,1,8,5,4,0,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,5,0] [0],.corner [1,72057594037927936,8,0,9,6,2,10,1,5,4,2,0,4,1,1,9,1,0,0] [0],.land 768 27593 2 0],[0,1,2,3,-9,-3461245456783267,1,-7,-10194676699144667,-6,-14797300033969906,-5,-9659185012507449]⟩
def localLedger : Ledger := fun key => if key = (768,27593,2,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9659185012507449,-9149062643003164),(-14797300033969906,-13598483966856393),(-10763603109415486,-10194676699144667),(-2719696793371279,-1359848396685640),(-3461245456783267,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,59590467218132224,7,6,2,7,1,5,4,0,2,0,3,1,1,2,1,0,0,5054599364107776,6,2,1,5,4,0,6,2,1,4,1,1,5,1,0,0,7412527455687936,8,6,2,7,1,8,5,4,0,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.land 768 27593 3 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,5,12,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,1,-9,-1629988893998114,3,4,-9,-1076360310941549,5,4,-9,-1076360310941549,-3,5305678314021330,-7,-10215507829005092,-6,-14710263827859314,-5,-9612128521296921]⟩
def localLedger : Ledger := fun key => if key = (768,27593,3,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9612128521296921,-9149062643003164),(-14710263827859314,-13598483966856393),(-10763603109415486,-10215507829005092),(-2719696793371279,-1359848396685640),(-2152720621883098,-1629988893998114)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 4 0,.corner [1,72057594037927936,9,9,6,2,10,1,8,5,12,0,2,0,4,1,1,6,1,0,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,-8787979877551284]⟩
def localLedger : Ledger := fun key => if key = (768,27593,4,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8787979877551284),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 6 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,0] [0]],[0,1,-7,-9980298871698368]⟩
def localLedger : Ledger := fun key => if key = (768,27593,6,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9980298871698368),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 7 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,1,6,0] [0]],[0,1,-7,-9322014559637056]⟩
def localLedger : Ledger := fun key => if key = (768,27593,7,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9322014559637056),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 8 0,.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-9196403761710140]⟩
def localLedger : Ledger := fun key => if key = (768,27593,8,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9196403761710140),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,59590467218132224,7,6,2,7,1,5,4,0,2,0,3,1,1,2,1,0,0,5054599364107776,6,2,1,5,4,0,6,2,1,4,1,1,5,1,0,0,7412527455687936,8,6,2,7,1,8,5,4,0,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,6,2,1,12,0,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,6,2,7,1,12,0,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,6,2,7,1,12,0,1,1,0] [0],.land 768 27593 10 0,.corner [1,72057594037927936,7,9,6,2,1,8,12,0,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,3,4,2,-9,-1829585547179413,-8,-5079529315205860,5,-7,-9461232713622095,-7,-9811609882327759,-6,-11656416155095803,-5,-9416398478611697]⟩
def localLedger : Ledger := fun key => if key = (768,27593,10,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9416398478611697,-9149062643003164),(-11656416155095803,-10878787173485114),(-9811609882327759,-9461232713622095),(-5079529315205860,-4079545190056918),(-2152720621883098,-1829585547179413)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,7,1,12,0] [0],.land 768 27593 11 0,.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,8,12,0] [0]],[0,1,2,-9,-1463773641830825,3,-7,-9047272644513304,-7,-10331404542679756]⟩
def localLedger : Ledger := fun key => if key = (768,27593,11,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10331404542679756,-9047272644513304),(-4079545190056918,-2719696793371279),(-2152720621883098,-1463773641830825)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S11O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 12 0,.corner [1,72057594037927936,7,9,6,2,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,8,6,2,7,1,8,5,4,0,0] [0]],[0,1,-9,-1230915203241619,2,-7,-9909728546401383]⟩
def localLedger : Ledger := fun key => if key = (768,27593,12,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9909728546401383),(-5439393586742557,-4079545190056918),(-2152720621883098,-1230915203241619)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 13 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,1,4,0] [0],.corner [1,72057594037927936,9,0,9,6,2,1,11,8,5,12,2,1,6,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0]],[0,1,-9,-744959509625773,2,-7,-9391852059202676]⟩
def localLedger : Ledger := fun key => if key = (768,27593,13,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9391852059202676),(-4079545190056918,-2719696793371279),(-2152720621883098,-744959509625773)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 14 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,9,9,6,2,1,11,8,5,12,0,2,0,5,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0]],[0,1,-9,-171322694432696,2,-7,-8855396962533169]⟩
def localLedger : Ledger := fun key => if key = (768,27593,14,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8855396962533169),(-5439393586742557,-4079545190056918),(-2152720621883098,-171322694432696)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 16 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,5,12,1,1,0] [0]],[0,1,-7,-9116124396192485]⟩
def localLedger : Ledger := fun key => if key = (768,27593,16,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9116124396192485),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S16O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 17 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,1,6,0] [0]],[0,1,-7,-9271088575626691]⟩
def localLedger : Ledger := fun key => if key = (768,27593,17,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9271088575626691),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,5,4,1,1,0] [0],.land 768 27593 18 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-9,-3717178178135299,2,-7,-9582517173602973]⟩
def localLedger : Ledger := fun key => if key = (768,27593,18,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9582517173602973),(-1359848396685640,0),(-3717178178135299,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S18O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 27593 20 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-8668511989516101]⟩
def localLedger : Ledger := fun key => if key = (768,27593,20,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8668511989516101),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L27593S20O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0137 : List (Ledger × CropRoute.Packet × Box) := [(P768L27593S1O0.localLedger,P768L27593S1O0.packet,P768L27593S1O0.box),(P768L27593S2O0.localLedger,P768L27593S2O0.packet,P768L27593S2O0.box),(P768L27593S3O0.localLedger,P768L27593S3O0.packet,P768L27593S3O0.box),(P768L27593S4O0.localLedger,P768L27593S4O0.packet,P768L27593S4O0.box),(P768L27593S6O0.localLedger,P768L27593S6O0.packet,P768L27593S6O0.box),(P768L27593S7O0.localLedger,P768L27593S7O0.packet,P768L27593S7O0.box),(P768L27593S8O0.localLedger,P768L27593S8O0.packet,P768L27593S8O0.box),(P768L27593S10O0.localLedger,P768L27593S10O0.packet,P768L27593S10O0.box),(P768L27593S11O0.localLedger,P768L27593S11O0.packet,P768L27593S11O0.box),(P768L27593S12O0.localLedger,P768L27593S12O0.packet,P768L27593S12O0.box),(P768L27593S13O0.localLedger,P768L27593S13O0.packet,P768L27593S13O0.box),(P768L27593S14O0.localLedger,P768L27593S14O0.packet,P768L27593S14O0.box),(P768L27593S16O0.localLedger,P768L27593S16O0.packet,P768L27593S16O0.box),(P768L27593S17O0.localLedger,P768L27593S17O0.packet,P768L27593S17O0.box),(P768L27593S18O0.localLedger,P768L27593S18O0.packet,P768L27593S18O0.box),(P768L27593S20O0.localLedger,P768L27593S20O0.packet,P768L27593S20O0.box)]
private theorem batchOK_Part0768Block0137 : CropRoute.batchPackets batchRows_Part0768Block0137 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L27593S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S1O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S2O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S3O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S4O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S6O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S7O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S8O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S10O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S11O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S12O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S13O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S14O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S16O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S17O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S18O0
namespace FifthStrict.CloudRoute.Crop.P768L27593S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0137 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0137 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L27593S20O0
