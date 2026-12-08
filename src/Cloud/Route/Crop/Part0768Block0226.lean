import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L30384S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,2,1,12,0,1,2,0] [0],.corner [1,72057594037927936,7,9,6,2,7,1,12,0,2,0,3,1,1,6,1,0,0] [0],.land 768 30384 3 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,-9,-565983578130308,-7,-9631578307079638,-5,-7989151551774637]⟩
def localLedger : Ledger := fun key => if key = (768,30384,3,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-7989151551774637,-7534522176590841),(-14278408165199213,-13598483966856393),(-9631578307079638,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-565983578130308)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30384S3O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0],.land 768 30384 6 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,8,6,2,7,1,8,5,4,0,0] [0]],[0,0,1,2,3,-9,-862226758739038,4,-7,-8848711458958331,-7,-9335045454942876,-6,-14784850643447973,-5,-7667173722031202,0,-4,-13866680530425708]⟩
def localLedger : Ledger := fun key => if key = (768,30384,6,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13866680530425708),(-7667173722031202,-7534522176590841),(-14784850643447973,-14278408165199213),(-9335045454942876,-8848711458958331),(-4079545190056918,-2719696793371279),(-1076360310941549,-862226758739038)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30384S6O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.land 768 30384 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,2,-9,-467746739602461,-5,-8057204905311877]⟩
def localLedger : Ledger := fun key => if key = (768,30384,7,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8057204905311877,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-467746739602461)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30384S7O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30384 16 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-85111547773838]⟩
def localLedger : Ledger := fun key => if key = (768,30384,16,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-85111547773838)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30384S16O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30384 18 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,1,6,0] [0]],[0,1,-9,-345568765455512]⟩
def localLedger : Ledger := fun key => if key = (768,30384,18,0) then some [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-345568765455512)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30384S18O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30389 13 0,.corner [1,72057594037927936,7,0,6,2,1,11,12,4,1,1,0] [0]],[0,1,-9,-50554166825129]⟩
def localLedger : Ledger := fun key => if key = (768,30389,13,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-50554166825129)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30389S13O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 30389 28 0,.corner [1,72057594037927936,8,0,9,6,2,1,11,5,4,1,3,0] [0]],[0,1,-9,-1136429683059386]⟩
def localLedger : Ledger := fun key => if key = (768,30389,28,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1136429683059386)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30389S28O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S31O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30389 31 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-220879584156341]⟩
def localLedger : Ledger := fun key => if key = (768,30389,31,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-220879584156341)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30389S31O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30389 33 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-154054812597447]⟩
def localLedger : Ledger := fun key => if key = (768,30389,33,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,-154054812597447)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30389S33O0
namespace FifthStrict.CloudRoute.Crop.P768L30392S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30392 7 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-101237316743586]⟩
def localLedger : Ledger := fun key => if key = (768,30392,7,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-1076360310941549,-101237316743586)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30392S7O0
namespace FifthStrict.CloudRoute.Crop.P768L30392S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30392 10 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0],.corner [1,72057594037927936,8,0,6,2,1,11,5,12,4,1,1,0] [0]],[0,1,-9,-123269646696623,2,-7,-8657871244604521]⟩
def localLedger : Ledger := fun key => if key = (768,30392,10,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8657871244604521),(-3059658892542689,-2719696793371279),(-1076360310941549,-123269646696623)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30392S10O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-7938157293193922,-7803612254326228),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30393 0 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0]],[0,1,-9,-539541323422150]⟩
def localLedger : Ledger := fun key => if key = (768,30393,0,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-7938157293193922,-7803612254326228),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-539541323422150)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30393S0O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30393 1 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0]],[0,1,-9,-543003690815673]⟩
def localLedger : Ledger := fun key => if key = (768,30393,1,0) then some [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-543003690815673)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30393S1O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 30393 2 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0]],[0,1,-9,-573584213149429]⟩
def localLedger : Ledger := fun key => if key = (768,30393,2,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-573584213149429)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30393S2O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0],.land 768 30393 3 0],[0,1,2,1,-9,-565737141158699,-7,-9582833506440801,-5,-7975232186334331]⟩
def localLedger : Ledger := fun key => if key = (768,30393,3,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-7975232186334331,-7534522176590841),(-14958332363542032,-14278408165199213),(-9582833506440801,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-565737141158699)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30393S3O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,1,0] [0],.land 768 30393 4 0],[0,1,0,-9,-302161270807064,-7,-9648343947484443]⟩
def localLedger : Ledger := fun key => if key = (768,30393,4,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9648343947484443,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-302161270807064)] else (none)
end FifthStrict.CloudRoute.Crop.P768L30393S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0226 : List (Ledger × CropRoute.Packet × Box) := [(P768L30384S3O0.localLedger,P768L30384S3O0.packet,P768L30384S3O0.box),(P768L30384S6O0.localLedger,P768L30384S6O0.packet,P768L30384S6O0.box),(P768L30384S7O0.localLedger,P768L30384S7O0.packet,P768L30384S7O0.box),(P768L30384S16O0.localLedger,P768L30384S16O0.packet,P768L30384S16O0.box),(P768L30384S18O0.localLedger,P768L30384S18O0.packet,P768L30384S18O0.box),(P768L30389S13O0.localLedger,P768L30389S13O0.packet,P768L30389S13O0.box),(P768L30389S28O0.localLedger,P768L30389S28O0.packet,P768L30389S28O0.box),(P768L30389S31O0.localLedger,P768L30389S31O0.packet,P768L30389S31O0.box),(P768L30389S33O0.localLedger,P768L30389S33O0.packet,P768L30389S33O0.box),(P768L30392S7O0.localLedger,P768L30392S7O0.packet,P768L30392S7O0.box),(P768L30392S10O0.localLedger,P768L30392S10O0.packet,P768L30392S10O0.box),(P768L30393S0O0.localLedger,P768L30393S0O0.packet,P768L30393S0O0.box),(P768L30393S1O0.localLedger,P768L30393S1O0.packet,P768L30393S1O0.box),(P768L30393S2O0.localLedger,P768L30393S2O0.packet,P768L30393S2O0.box),(P768L30393S3O0.localLedger,P768L30393S3O0.packet,P768L30393S3O0.box),(P768L30393S4O0.localLedger,P768L30393S4O0.packet,P768L30393S4O0.box)]
private theorem batchOK_Part0768Block0226 : CropRoute.batchPackets batchRows_Part0768Block0226 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L30384S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30384S3O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30384S6O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30384S7O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30384S16O0
namespace FifthStrict.CloudRoute.Crop.P768L30384S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30384S18O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30389S13O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30389S28O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S31O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30389S31O0
namespace FifthStrict.CloudRoute.Crop.P768L30389S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30389S33O0
namespace FifthStrict.CloudRoute.Crop.P768L30392S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30392S7O0
namespace FifthStrict.CloudRoute.Crop.P768L30392S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30392S10O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30393S0O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30393S1O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30393S2O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30393S3O0
namespace FifthStrict.CloudRoute.Crop.P768L30393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0226 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0226 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L30393S4O0
