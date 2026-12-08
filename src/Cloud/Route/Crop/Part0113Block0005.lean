import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L315S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5269412537156851,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,3,1,4,0] [0],.land 113 315 0 0],[0,1,-7,-11881321597031044]⟩
def localLedger : Ledger := fun key => if key = (113,315,0,0) then some [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5269412537156851,5439393586742556),(-11881321597031044,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L315S0O0
namespace FifthStrict.CloudRoute.Crop.P113L315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5099431487571146,5269412537156851),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,3,1,4,0] [0],.land 113 315 1 0],[0,1,-7,-11876704146405093]⟩
def localLedger : Ledger := fun key => if key = (113,315,1,0) then some [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(5099431487571146,5269412537156851),(-11876704146405093,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L315S1O0
namespace FifthStrict.CloudRoute.Crop.P113L326S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,11,1,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,8,5,10,11,1,3,4,1,3,0] [2,5,0,0,0],.corner [1,72057594037927936,9,0,9,8,5,10,11,1,3,4,1,4,0] [0],.corner [1,72057594037927936,8,0,8,5,10,11,1,3,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,0,9,8,5,10,11,1,3,4,2,0,4,1,1,9,1,0,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,8,0,8,5,10,11,1,3,4,0] [0],.corner [1,72057594037927936,8,0,8,5,10,11,1,3,7,1,3,0] [0],.corner [1,72057594037927936,8,0,8,5,10,11,1,3,4,1,3,0] [0],.corner [1,72057594037927936,8,0,9,5,10,11,1,3,7,1,3,0] [0],.corner [1,72057594037927936,8,0,9,5,10,11,1,3,4,1,3,0] [0],.corner [1,72057594037927936,9,0,8,5,2,10,11,1,3,4,2,0,4,1,1,8,1,0,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,10,0,9,8,5,2,10,11,1,3,4,2,0,5,1,1,9,1,2,2,5,1,1,5,1,0,0,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,5,10,11,3,4,2,0,3,1,1,9,1,0,0] [2,10,0,12,0,0,0],.land 113 326 6 0],[0,1,2,3,-3,3537118876014220,4,5,-3,3537118876014220,-4,13598483966856391,4,-8,8159090380113834,-2,82238013867330617,1,6,7,8,-5,-6458161865649292,-6,2719696793371278,6,9,10,-5,-6458161865649292,-6,2719696793371278,-3,3537118876014220,11,12,-3,3537118876014220,-4,13598483966856391,4,-8,8159090380113834,-2,82238013867330617,-1,70742377520284405,13,-3,7074237752028440,-1,66026219018932111,14,-7,-11481507154207839]⟩
def localLedger : Ledger := fun key => if key = (113,326,6,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L326S6O0
namespace FifthStrict.CloudRoute.Crop.P113L326S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,2,10,11,3,4,2,0,4,1,1,9,1,0,0] [2,10,0,1,12,0,0,0,0],.land 113 326 14 0],[0,1,-7,-11481507154207839]⟩
def localLedger : Ledger := fun key => if key = (113,326,14,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L326S14O0
namespace FifthStrict.CloudRoute.Crop.P113L326S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,11,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,3,4,2,2,6,1,1,1,1,0,0] [12,10,0,0,0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L326S20O0
namespace FifthStrict.CloudRoute.Crop.P113L326S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,11,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,5,1,11,3,7,4,2,2,6,1,1,1,1,0,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L326S23O0
namespace FifthStrict.CloudRoute.Crop.P113L326S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,3,11,4,2,2,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,1,3,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L326S27O0
namespace FifthStrict.CloudRoute.Crop.P113L345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,2,1,0] [0],.land 113 345 1 0,.corner [1,72057594037927936,8,0,8,5,2,3,11,4,12,2,2,6,1,1,2,1,0,0] [0]],[0,1,2,-9,-368233040508261,-6,2832431980107527,0,-4,18765887878279475]⟩
def localLedger : Ledger := fun key => if key = (113,345,1,0) then some [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-368233040508261)] else (none)
end FifthStrict.CloudRoute.Crop.P113L345S1O0
namespace FifthStrict.CloudRoute.Crop.P113L345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,2,1,0] [0],.corner [1,72057594037927936,8,0,9,5,2,3,1,11,4,2,3,7,1,1,3,1,0,0] [0],.land 113 345 2 0,.corner [1,72057594037927936,9,0,9,8,5,2,3,11,4,12,2,0,5,1,1,9,1,2,2,5,1,1,5,1,0,0,0] [0]],[0,1,2,3,-9,-354769799638215,-9,-3702778909118700,-6,2832431980107527,0,-4,18765887878279475]⟩
def localLedger : Ledger := fun key => if key = (113,345,2,0) then some [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-3702778909118700,-354769799638215)] else (none)
end FifthStrict.CloudRoute.Crop.P113L345S2O0
namespace FifthStrict.CloudRoute.Crop.P113L345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,2,1,0] [0],.land 113 345 3 0,.corner [1,72057594037927936,8,0,8,5,2,3,11,4,12,1,1,0] [0]],[0,1,2,-9,-659051725437815,-6,2832431980107527,0,-4,18765887878279475]⟩
def localLedger : Ledger := fun key => if key = (113,345,3,0) then some [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-659051725437815)] else (none)
end FifthStrict.CloudRoute.Crop.P113L345S3O0
namespace FifthStrict.CloudRoute.Crop.P113L361S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,62871847170866688,5,0,5,1,7,4,0,9185746867061248,5,0,5,3,7,4,0] [0],.land 113 361 1 0],[0,1,-7,-12223879796207651]⟩
def localLedger : Ledger := fun key => if key = (113,361,1,0) then some [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12223879796207651,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L361S1O0
namespace FifthStrict.CloudRoute.Crop.P113L368S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 368 2 0,.corner [1,72057594037927936,7,0,9,2,5,1,11,4,2,2,6,1,1,5,1,0,0] [0]],[0,1,-6,5108446027693281]⟩
def localLedger : Ledger := fun key => if key = (113,368,2,0) then some [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5108446027693281),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L368S2O0
namespace FifthStrict.CloudRoute.Crop.P113L371S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,11,4,0] [0],.land 113 371 8 0,.corner [1,72057594037927936,8,0,8,2,5,1,11,4,12,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,5,1,11,4,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,-287282818790112,0,-6,5228971721208940,3,-5,-7658803511907756,-4,11142964724746964]⟩
def localLedger : Ledger := fun key => if key = (113,371,8,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(11142964724746964,13598483966856391),(-8610882487532389,-7658803511907756),(2719696793371278,5228971721208940),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-287282818790112)] else (none)
end FifthStrict.CloudRoute.Crop.P113L371S8O0
namespace FifthStrict.CloudRoute.Crop.P113L371S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,2,10,3,1,4,2,0,4,1,1,9,1,0,0] [0],.land 113 371 9 0,.corner [1,72057594037927936,9,0,9,5,2,3,1,11,4,7,1,3,0] [0]],[0,1,-9,-4123176603678839,2,-4,16086602785084518]⟩
def localLedger : Ledger := fun key => if key = (113,371,9,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16086602785084518),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4123176603678839,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L371S9O0
namespace FifthStrict.CloudRoute.Crop.P113L373S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,1,4,0] [0],.land 113 373 2 0],[0,1,-9,-3787294540589845]⟩
def localLedger : Ledger := fun key => if key = (113,373,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3787294540589845,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L373S2O0
namespace FifthStrict.CloudRoute.Crop.P113L378S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,1,7,4,2,0,4,1,1,9,1,0,0] [0],.land 113 378 0 0],[0,1,-9,-4280669284087836]⟩
def localLedger : Ledger := fun key => if key = (113,378,0,0) then some [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(1359848396685639,2719696793371278),(-4280669284087836,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L378S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P113L315S0O0.localLedger,P113L315S0O0.packet,P113L315S0O0.box),(P113L315S1O0.localLedger,P113L315S1O0.packet,P113L315S1O0.box),(P113L326S6O0.localLedger,P113L326S6O0.packet,P113L326S6O0.box),(P113L326S14O0.localLedger,P113L326S14O0.packet,P113L326S14O0.box),(P113L326S20O0.localLedger,P113L326S20O0.packet,P113L326S20O0.box),(P113L326S23O0.localLedger,P113L326S23O0.packet,P113L326S23O0.box),(P113L326S27O0.localLedger,P113L326S27O0.packet,P113L326S27O0.box),(P113L345S1O0.localLedger,P113L345S1O0.packet,P113L345S1O0.box),(P113L345S2O0.localLedger,P113L345S2O0.packet,P113L345S2O0.box),(P113L345S3O0.localLedger,P113L345S3O0.packet,P113L345S3O0.box),(P113L361S1O0.localLedger,P113L361S1O0.packet,P113L361S1O0.box),(P113L368S2O0.localLedger,P113L368S2O0.packet,P113L368S2O0.box),(P113L371S8O0.localLedger,P113L371S8O0.packet,P113L371S8O0.box),(P113L371S9O0.localLedger,P113L371S9O0.packet,P113L371S9O0.box),(P113L373S2O0.localLedger,P113L373S2O0.packet,P113L373S2O0.box),(P113L378S0O0.localLedger,P113L378S0O0.packet,P113L378S0O0.box)]
private theorem batchOK_Part0113Block0005 : CropRoute.batchPackets batchRows_Part0113Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L315S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L315S0O0
namespace FifthStrict.CloudRoute.Crop.P113L315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L315S1O0
namespace FifthStrict.CloudRoute.Crop.P113L326S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L326S6O0
namespace FifthStrict.CloudRoute.Crop.P113L326S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L326S14O0
namespace FifthStrict.CloudRoute.Crop.P113L326S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L326S20O0
namespace FifthStrict.CloudRoute.Crop.P113L326S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L326S23O0
namespace FifthStrict.CloudRoute.Crop.P113L326S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L326S27O0
namespace FifthStrict.CloudRoute.Crop.P113L345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L345S1O0
namespace FifthStrict.CloudRoute.Crop.P113L345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L345S2O0
namespace FifthStrict.CloudRoute.Crop.P113L345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L345S3O0
namespace FifthStrict.CloudRoute.Crop.P113L361S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L361S1O0
namespace FifthStrict.CloudRoute.Crop.P113L368S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L368S2O0
namespace FifthStrict.CloudRoute.Crop.P113L371S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L371S8O0
namespace FifthStrict.CloudRoute.Crop.P113L371S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L371S9O0
namespace FifthStrict.CloudRoute.Crop.P113L373S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L373S2O0
namespace FifthStrict.CloudRoute.Crop.P113L378S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L378S0O0
