import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L60S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-7534522176590841,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,3,1,2,0,3,1,1,9,1,0,0] [0],.land 880 60 0 0],[0,1,-5,-14609350770288898]⟩
def localLedger : Ledger := fun key => if key = (880,60,0,0) then some [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-14609350770288898,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-7534522176590841,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P880L60S0O0
namespace FifthStrict.CloudRoute.Crop.P880L63S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,12,0] [0],.land 880 63 0 0],[0,1,-5,-13185045955016407]⟩
def localLedger : Ledger := fun key => if key = (880,63,0,0) then some [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-13185045955016407,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L63S0O0
namespace FifthStrict.CloudRoute.Crop.P880L63S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,12,0] [0],.land 880 63 1 0],[0,1,-5,-13185045955016407]⟩
def localLedger : Ledger := fun key => if key = (880,63,1,0) then some [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-13185045955016407,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L63S1O0
namespace FifthStrict.CloudRoute.Crop.P880L63S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,10,1,0] [0],.land 880 63 2 0],[0,1,-5,-13700832771988014]⟩
def localLedger : Ledger := fun key => if key = (880,63,2,0) then some [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-13700832771988014,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L63S2O0
namespace FifthStrict.CloudRoute.Crop.P880L63S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,2,0,3,1,1,2,1,0,0] [6,2,0,9,10,0,1,0,0,0,0],.corner [5,33463524971036928,8,9,2,10,3,1,4,12,0,2,1,5,1,1,10,1,0,0,13697931061152768,7,10,1,4,12,0,9,2,2,2,6,1,1,12,1,0,0,17566300010909952,7,4,0,9,2,10,11,1,2,0,3,1,1,0,1,0,0,5779162605696768,6,2,10,1,4,12,0,2,0,3,1,1,10,1,0,0,1550675389131520,6,10,1,12,0,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [2,54352443566075648,6,2,10,1,8,5,0,0,17705150471852288,6,0,2,10,11,1,8,0] [2,0,6,9,1,0,12,0,0,0,0],.corner [1,72057594037927936,7,0,2,10,11,1,8,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,11,1,8,0] [0]],[0,1,1,1,2,-9,-4843621399236970,3,-7,-4305441243766195,-1,63668139768255964,-9,-5381801554707744,-6,5439393586742556,4,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L63S3O0
namespace FifthStrict.CloudRoute.Crop.P880L63S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [5,33463524971036928,8,9,2,10,3,1,4,12,0,2,1,5,1,1,10,1,0,0,13697931061152768,7,10,1,4,12,0,9,2,2,2,6,1,1,12,1,0,0,17566300010909952,7,4,0,9,2,10,11,1,2,0,3,1,1,0,1,0,0,5779162605696768,6,2,10,1,4,12,0,2,0,3,1,1,10,1,0,0,1550675389131520,6,10,1,12,0,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,11,1,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,7,1,0] [0],.corner [1,72057594037927936,5,0,2,7,1,12,0] [0]],[0,0,1,0,-5,-12916323731298583,-1,63668139768255964,-9,-5381801554707744,2,-6,16318180760227669,0,0,3,0,-5,-12916323731298583,-1,63668139768255964,-9,-5381801554707744,2,-6,16318180760227669,-2,346637649849393573]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L63S4O0
namespace FifthStrict.CloudRoute.Crop.P880L63S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [5,33463524971036928,8,9,2,10,3,1,4,12,0,2,1,5,1,1,10,1,0,0,13697931061152768,7,10,1,4,12,0,9,2,2,2,6,1,1,12,1,0,0,17566300010909952,7,4,0,9,2,10,11,1,2,0,3,1,1,0,1,0,0,5779162605696768,6,2,10,1,4,12,0,2,0,3,1,1,10,1,0,0,1550675389131520,6,10,1,12,0,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [2,35360973785878272,5,0,2,7,1,12,0,36696620252049664,5,0,2,7,1,8,0] [0],.corner [1,72057594037927936,5,0,2,7,1,8,0] [0],.corner [2,35360973785878272,5,0,2,7,1,12,0,36696620252049664,5,0,2,7,1,8,0] [2,0,0]],[0,1,-9,-5381801554707744,2,-6,16318180760227669,3,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L63S5O0
namespace FifthStrict.CloudRoute.Crop.P880L64S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,1,0] [0],.land 880 64 0 0],[0,1,-5,-14068927461915723]⟩
def localLedger : Ledger := fun key => if key = (880,64,0,0) then some [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S0O0
namespace FifthStrict.CloudRoute.Crop.P880L64S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,3,1,1,4,0] [0],.corner [4,4322371576172544,7,9,2,3,1,4,12,0,2,1,4,1,1,3,1,0,0,21266666945796864,7,10,11,1,4,0,9,2,2,3,6,1,1,0,1,0,0,36170815031052544,6,10,1,4,0,9,2,2,2,5,1,1,0,1,0,0,10297740484905984,6,10,1,12,0,9,2,2,1,4,1,1,12,1,0,0] [12,10,0,4,0,0,0],.land 880 64 1 0],[0,1,2,-7,-16469921082904620,-5,-14068927461915723]⟩
def localLedger : Ledger := fun key => if key = (880,64,1,0) then some [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(0,5439393586742556),(-16469921082904620,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S1O0
namespace FifthStrict.CloudRoute.Crop.P880L64S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,1,0] [0],.land 880 64 2 0],[0,1,-5,-14191254595282330]⟩
def localLedger : Ledger := fun key => if key = (880,64,2,0) then some [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14191254595282330,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S2O0
namespace FifthStrict.CloudRoute.Crop.P880L64S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,8,5,2,0,3,1,1,9,1,0,0] [0],.land 880 64 3 0,.corner [4,4322371576172544,7,9,2,3,1,4,12,0,2,1,4,1,1,3,1,0,0,21266666945796864,7,10,11,1,4,0,9,2,2,3,6,1,1,0,1,0,0,36170815031052544,6,10,1,4,0,9,2,2,2,5,1,1,0,1,0,0,10297740484905984,6,10,1,12,0,9,2,2,1,4,1,1,12,1,0,0] [10,0,4,0,12,0,0]],[0,1,2,-7,-2796167554756059,-5,-12070686792434897]⟩
def localLedger : Ledger := fun key => if key = (880,64,3,0) then some [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12070686792434897,-8610882487532389),(0,10878787173485113),(-8610882487532389,-2796167554756059),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S3O0
namespace FifthStrict.CloudRoute.Crop.P880L64S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,1,8,0] [0],.land 880 64 4 0,.corner [4,4322371576172544,7,9,2,3,1,4,12,0,2,1,4,1,1,3,1,0,0,21266666945796864,7,10,11,1,4,0,9,2,2,3,6,1,1,0,1,0,0,36170815031052544,6,10,1,4,0,9,2,2,2,5,1,1,0,1,0,0,10297740484905984,6,10,1,12,0,9,2,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,-7,-5025703013035468,-5,-10579155124228781]⟩
def localLedger : Ledger := fun key => if key = (880,64,4,0) then some [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-10579155124228781,-8610882487532389),(0,10878787173485113),(-8610882487532389,-5025703013035468),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S4O0
namespace FifthStrict.CloudRoute.Crop.P880L64S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,3,1,2,0,3,1,1,9,1,0,0] [0],.land 880 64 5 0],[0,1,-5,-15168777827937695]⟩
def localLedger : Ledger := fun key => if key = (880,64,5,0) then some [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15168777827937695,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S5O0
namespace FifthStrict.CloudRoute.Crop.P880L64S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,1,0] [0],.land 880 64 6 0],[0,1,-5,-15097007743699979]⟩
def localLedger : Ledger := fun key => if key = (880,64,6,0) then some [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15097007743699979,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L64S6O0
namespace FifthStrict.CloudRoute.Crop.P880L126S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,11,1,0,9,2,0] [0],.land 880 126 1 0],[0,1,-5,-12204335614976744]⟩
def localLedger : Ledger := fun key => if key = (880,126,1,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12204335614976744,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P880L126S1O0
namespace FifthStrict.CloudRoute.Crop.P880L126S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,11,1,0,9,2,0] [0],.land 880 126 2 0,.corner [1,72057594037927936,9,0,9,2,7,10,11,1,8,5,2,0,4,1,1,9,1,0,2,0,3,1,1,11,1,0,0] [0]],[0,1,2,-7,-9185438037049449,-5,-12204335614976744]⟩
def localLedger : Ledger := fun key => if key = (880,126,2,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12204335614976744,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9185438037049449),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P880L126S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P880L60S0O0.localLedger,P880L60S0O0.packet,P880L60S0O0.box),(P880L63S0O0.localLedger,P880L63S0O0.packet,P880L63S0O0.box),(P880L63S1O0.localLedger,P880L63S1O0.packet,P880L63S1O0.box),(P880L63S2O0.localLedger,P880L63S2O0.packet,P880L63S2O0.box),(P880L63S3O0.localLedger,P880L63S3O0.packet,P880L63S3O0.box),(P880L63S4O0.localLedger,P880L63S4O0.packet,P880L63S4O0.box),(P880L63S5O0.localLedger,P880L63S5O0.packet,P880L63S5O0.box),(P880L64S0O0.localLedger,P880L64S0O0.packet,P880L64S0O0.box),(P880L64S1O0.localLedger,P880L64S1O0.packet,P880L64S1O0.box),(P880L64S2O0.localLedger,P880L64S2O0.packet,P880L64S2O0.box),(P880L64S3O0.localLedger,P880L64S3O0.packet,P880L64S3O0.box),(P880L64S4O0.localLedger,P880L64S4O0.packet,P880L64S4O0.box),(P880L64S5O0.localLedger,P880L64S5O0.packet,P880L64S5O0.box),(P880L64S6O0.localLedger,P880L64S6O0.packet,P880L64S6O0.box),(P880L126S1O0.localLedger,P880L126S1O0.packet,P880L126S1O0.box),(P880L126S2O0.localLedger,P880L126S2O0.packet,P880L126S2O0.box)]
private theorem batchOK_Part0880Block0000 : CropRoute.batchPackets batchRows_Part0880Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L60S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L60S0O0
namespace FifthStrict.CloudRoute.Crop.P880L63S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S0O0
namespace FifthStrict.CloudRoute.Crop.P880L63S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S1O0
namespace FifthStrict.CloudRoute.Crop.P880L63S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S2O0
namespace FifthStrict.CloudRoute.Crop.P880L63S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S3O0
namespace FifthStrict.CloudRoute.Crop.P880L63S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S4O0
namespace FifthStrict.CloudRoute.Crop.P880L63S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L63S5O0
namespace FifthStrict.CloudRoute.Crop.P880L64S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S0O0
namespace FifthStrict.CloudRoute.Crop.P880L64S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S1O0
namespace FifthStrict.CloudRoute.Crop.P880L64S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S2O0
namespace FifthStrict.CloudRoute.Crop.P880L64S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S3O0
namespace FifthStrict.CloudRoute.Crop.P880L64S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S4O0
namespace FifthStrict.CloudRoute.Crop.P880L64S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S5O0
namespace FifthStrict.CloudRoute.Crop.P880L64S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L64S6O0
namespace FifthStrict.CloudRoute.Crop.P880L126S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L126S1O0
namespace FifthStrict.CloudRoute.Crop.P880L126S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L126S2O0
