import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P609L54S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0],.land 609 54 4 0],[0,1,-5,-8240333515951748]⟩
def localLedger : Ledger := fun key => if key = (609,54,4,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8240333515951748,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L54S4O0
namespace FifthStrict.CloudRoute.Crop.P609L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,5,12,2,1,5,1,1,2,1,0,0] [0],.land 609 62 0 0],[0,1,-5,-11003767467464198]⟩
def localLedger : Ledger := fun key => if key = (609,62,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-11003767467464198,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L62S0O0
namespace FifthStrict.CloudRoute.Crop.P609L67S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,7,3,5,0] [12,0,0],.corner [1,72057594037927936,5,0,9,2,3,4,0] [0],.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,0,9,2,1,3,4,2,2,5,1,1,1,1,0,0] [10,0,0],.corner [1,72057594037927936,6,0,9,7,2,3,4,2,1,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,9,7,2,1,3,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,7,2,3,5,2,1,4,1,1,7,1,0,0] [0],.land 609 67 8 0],[0,1,2,3,4,-4,19037877553598947,-2,308613621932240706,-1,61310060517579817,4,-3,7074237752028440,5,-1,66026219018932111,6,7,-9,-7644990791706626,-7,-11284772628661727,-5,-7495305551611638]⟩
def localLedger : Ledger := fun key => if key = (609,67,8,0) then some [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-7495305551611638,-4305441243766195),(5439393586742556,10878787173485113),(-11284772628661727,-10763603109415486),(-5439393586742557,0),(-7644990791706626,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P609L67S8O0
namespace FifthStrict.CloudRoute.Crop.P609L78S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,0,9,2,1,5,0] [0],.land 609 78 0 0],[0,1,2,0,-6,5327083179523162,-5,-7508178640786514,-4,111691432486609]⟩
def localLedger : Ledger := fun key => if key = (609,78,0,0) then some [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(111691432486609,5439393586742556),(-7508178640786514,-4305441243766195),(0,5327083179523162),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L78S0O0
namespace FifthStrict.CloudRoute.Crop.P609L78S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,5,4,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0],.land 609 78 1 0],[0,1,2,0,-6,4783905829905857,-5,-7223422161243371,-4,649432036633752]⟩
def localLedger : Ledger := fun key => if key = (609,78,1,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(649432036633752,5439393586742556),(-7223422161243371,-4305441243766195),(0,4783905829905857),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L78S1O0
namespace FifthStrict.CloudRoute.Crop.P609L78S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0],.land 609 78 2 0],[0,1,-5,-7784713348849930]⟩
def localLedger : Ledger := fun key => if key = (609,78,2,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-7784713348849930,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L78S2O0
namespace FifthStrict.CloudRoute.Crop.P609L100S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,0,9,2,1,5,0] [0],.land 609 100 0 0,.corner [1,72057594037927936,8,0,9,2,7,1,3,5,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,2,3,-6,4193435640169580,-5,-6825847989018806,-4,1246776520841248]⟩
def localLedger : Ledger := fun key => if key = (609,100,0,0) then some [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(1246776520841248,5439393586742556),(-6825847989018806,-4305441243766195),(0,4193435640169580),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L100S0O0
namespace FifthStrict.CloudRoute.Crop.P609L118S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,5,12,2,2,4,1,1,1,1,0,0] [0],.land 609 118 0 0],[0,1,-5,-8400498812523612]⟩
def localLedger : Ledger := fun key => if key = (609,118,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8400498812523612,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L118S0O0
namespace FifthStrict.CloudRoute.Crop.P609L135S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4305441243766195,0),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,3,5,0] [10,0,4,2,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P609L135S0O0
namespace FifthStrict.CloudRoute.Crop.P609L135S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 135 1 0,.corner [1,72057594037927936,7,0,9,7,1,3,4,12,2,1,4,1,1,7,1,0,0] [0]],[0,1,-5,-34078197948357]⟩
def localLedger : Ledger := fun key => if key = (609,135,1,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-34078197948357),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L135S1O0
namespace FifthStrict.CloudRoute.Crop.P609L174S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,4,12,2,2,6,1,1,2,1,0,0] [0],.land 609 174 0 0],[0,1,-7,-12613820186919839]⟩
def localLedger : Ledger := fun key => if key = (609,174,0,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12613820186919839,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L174S0O0
namespace FifthStrict.CloudRoute.Crop.P609L196S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,4461249582668544,6,5,0,2,8,3,1,2,0,2,1,1,0,1,0,0,12793992817436928,4,2,1,5,0,0,54802351637822464,5,2,7,3,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,7,3,1,5,2,0,4,1,1,9,1,0,0] [0],.land 609 196 1 0],[0,1,2,-9,-7500312113245394,0,-7,-11029788905823173,0,-6,21607886945147418,-5,-13579484901324382]⟩
def localLedger : Ledger := fun key => if key = (609,196,1,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-13579484901324382,-12916323731298583),(10878787173485113,21607886945147418),(-17221764975064777,-11029788905823173),(-5439393586742557,0),(-7500312113245394,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L196S1O0
namespace FifthStrict.CloudRoute.Crop.P609L426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11301783264886261,-10763603109415486),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,1,5,0] [0],.land 609 426 0 0],[0,1,-9,-6462083960492776]⟩
def localLedger : Ledger := fun key => if key = (609,426,0,0) then some [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11301783264886261,-10763603109415486),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6462083960492776,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L426S0O0
namespace FifthStrict.CloudRoute.Crop.P609L426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,3,1,5,0] [0],.land 609 426 1 0,.corner [1,72057594037927936,5,0,2,7,3,5,0] [0]],[0,1,-9,-6371029822938629,2,-6,16948004484371822]⟩
def localLedger : Ledger := fun key => if key = (609,426,1,0) then some [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16948004484371822),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-6371029822938629,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L426S1O0
namespace FifthStrict.CloudRoute.Crop.P609L711S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,7,1,3,4,2,0,3,1,1,9,1,0,0] [0],.land 609 711 2 0],[0,1,-7,-12362360801005681]⟩
def localLedger : Ledger := fun key => if key = (609,711,2,0) then some [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12362360801005681,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P609L711S2O0
namespace FifthStrict.CloudRoute.Crop.P609L835S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,3,7,1,1,1,1,0,0] [0],.land 609 835 0 0],[0,1,0,-6,3836152471651322,-4,1671218808154735]⟩
def localLedger : Ledger := fun key => if key = (609,835,0,0) then some [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(1671218808154735,5439393586742556),(-6996342021120067,-6458161865649292),(0,3836152471651322),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L835S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0609Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P609L54S4O0.localLedger,P609L54S4O0.packet,P609L54S4O0.box),(P609L62S0O0.localLedger,P609L62S0O0.packet,P609L62S0O0.box),(P609L67S8O0.localLedger,P609L67S8O0.packet,P609L67S8O0.box),(P609L78S0O0.localLedger,P609L78S0O0.packet,P609L78S0O0.box),(P609L78S1O0.localLedger,P609L78S1O0.packet,P609L78S1O0.box),(P609L78S2O0.localLedger,P609L78S2O0.packet,P609L78S2O0.box),(P609L100S0O0.localLedger,P609L100S0O0.packet,P609L100S0O0.box),(P609L118S0O0.localLedger,P609L118S0O0.packet,P609L118S0O0.box),(P609L135S0O0.localLedger,P609L135S0O0.packet,P609L135S0O0.box),(P609L135S1O0.localLedger,P609L135S1O0.packet,P609L135S1O0.box),(P609L174S0O0.localLedger,P609L174S0O0.packet,P609L174S0O0.box),(P609L196S1O0.localLedger,P609L196S1O0.packet,P609L196S1O0.box),(P609L426S0O0.localLedger,P609L426S0O0.packet,P609L426S0O0.box),(P609L426S1O0.localLedger,P609L426S1O0.packet,P609L426S1O0.box),(P609L711S2O0.localLedger,P609L711S2O0.packet,P609L711S2O0.box),(P609L835S0O0.localLedger,P609L835S0O0.packet,P609L835S0O0.box)]
private theorem batchOK_Part0609Block0000 : CropRoute.batchPackets batchRows_Part0609Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P609L54S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L54S4O0
namespace FifthStrict.CloudRoute.Crop.P609L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L62S0O0
namespace FifthStrict.CloudRoute.Crop.P609L67S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L67S8O0
namespace FifthStrict.CloudRoute.Crop.P609L78S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L78S0O0
namespace FifthStrict.CloudRoute.Crop.P609L78S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L78S1O0
namespace FifthStrict.CloudRoute.Crop.P609L78S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L78S2O0
namespace FifthStrict.CloudRoute.Crop.P609L100S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L100S0O0
namespace FifthStrict.CloudRoute.Crop.P609L118S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L118S0O0
namespace FifthStrict.CloudRoute.Crop.P609L135S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L135S0O0
namespace FifthStrict.CloudRoute.Crop.P609L135S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L135S1O0
namespace FifthStrict.CloudRoute.Crop.P609L174S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L174S0O0
namespace FifthStrict.CloudRoute.Crop.P609L196S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L196S1O0
namespace FifthStrict.CloudRoute.Crop.P609L426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L426S0O0
namespace FifthStrict.CloudRoute.Crop.P609L426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L426S1O0
namespace FifthStrict.CloudRoute.Crop.P609L711S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L711S2O0
namespace FifthStrict.CloudRoute.Crop.P609L835S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L835S0O0
