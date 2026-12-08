import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L230S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 230 0 0,.corner [1,72057594037927936,6,0,2,5,1,11,4,1,3,0] [0],.corner [1,72057594037927936,5,0,5,1,11,4,0] [0]],[0,1,-9,-367532640694212,2,-5,-5511421637166929]⟩
def localLedger : Ledger := fun key => if key = (113,230,0,0) then some [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-6458161865649292,-5511421637166929),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-367532640694212)] else (none)
end FifthStrict.CloudRoute.Crop.P113L230S0O0
namespace FifthStrict.CloudRoute.Crop.P113L250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,3,1,7,2,1,5,1,1,2,1,0,0] [0],.land 113 250 0 0],[0,1,-5,-12691929898281012]⟩
def localLedger : Ledger := fun key => if key = (113,250,0,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12691929898281012,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L250S0O0
namespace FifthStrict.CloudRoute.Crop.P113L250S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,11,1,7,2,0,3,1,1,9,1,0,0] [10,0,12,0,0],.corner [1,72057594037927936,5,0,5,10,11,7,0] [0],.land 113 250 3 0],[0,1,2,-7,-11481507154207839,-5,-9767134494135669]⟩
def localLedger : Ledger := fun key => if key = (113,250,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-9767134494135669,-8610882487532389),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L250S3O0
namespace FifthStrict.CloudRoute.Crop.P113L250S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,11,1,7,2,0,3,1,1,9,1,0,0] [0],.land 113 250 10 0],[0,1,-5,-11423163561467209]⟩
def localLedger : Ledger := fun key => if key = (113,250,10,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11423163561467209,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L250S10O0
namespace FifthStrict.CloudRoute.Crop.P113L250S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,11,7,1,3,0] [0],.land 113 250 12 0],[0,1,-5,-11653921521190210]⟩
def localLedger : Ledger := fun key => if key = (113,250,12,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-11653921521190210,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L250S12O0
namespace FifthStrict.CloudRoute.Crop.P113L250S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,7,2,0,3,1,1,9,1,0,0] [0],.land 113 250 13 0],[0,1,-5,-11653206709857354]⟩
def localLedger : Ledger := fun key => if key = (113,250,13,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-11653206709857354,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L250S13O0
namespace FifthStrict.CloudRoute.Crop.P113L268S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(0,3537118876014220),(12238635570170752,13598483966856391),(-9956332876209325,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-12109053498092422),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,5,1,7,12,1,4,0] [0],.land 113 268 0 0,.corner [1,72057594037927936,7,0,8,2,5,1,7,12,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,-3069287453438017,0,-6,6690929511670010,-4,12348004766545504]⟩
def localLedger : Ledger := fun key => if key = (113,268,0,0) then some [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(0,3537118876014220),(12348004766545504,13598483966856391),(-9956332876209325,-9687242798473938),(5439393586742556,6690929511670010),(-12378143575827809,-12109053498092422),(0,2719696793371278),(-4305441243766195,-3069287453438017)] else (none)
end FifthStrict.CloudRoute.Crop.P113L268S0O0
namespace FifthStrict.CloudRoute.Crop.P113L268S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,10,1,7,0] [0],.land 113 268 1 0,.corner [1,72057594037927936,7,0,2,5,10,11,1,7,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-8,5006251786100870,0,-6,7088165733778538,-4,11949646607697806]⟩
def localLedger : Ledger := fun key => if key = (113,268,1,0) then some [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(11949646607697806,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,7088165733778538),(-12378143575827809,-11839963420357035),(2719696793371278,5006251786100870),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L268S1O0
namespace FifthStrict.CloudRoute.Crop.P113L280S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,1,11,7,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,3,1,7,0] [0],.land 113 280 0 0],[0,1,2,-9,-4223014561946209,-4,16493135877975818]⟩
def localLedger : Ledger := fun key => if key = (113,280,0,0) then some [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16493135877975818,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4223014561946209,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L280S0O0
namespace FifthStrict.CloudRoute.Crop.P113L280S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,1,11,7,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,3,1,7,0] [0],.land 113 280 1 0],[0,1,2,-9,-4215792949871728,-4,16468949746536988]⟩
def localLedger : Ledger := fun key => if key = (113,280,1,0) then some [(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16468949746536988,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4215792949871728,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L280S1O0
namespace FifthStrict.CloudRoute.Crop.P113L280S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,2,10,3,1,7,2,0,4,1,1,9,1,0,0] [0],.land 113 280 2 0,.corner [1,72057594037927936,7,0,9,5,2,3,11,7,2,2,6,1,1,2,1,0,0] [0]],[0,1,-9,-4140024389740847,2,-4,18428878834419729]⟩
def localLedger : Ledger := fun key => if key = (113,280,2,0) then some [(71921417145622478,73100456770960552),(83564433445835949,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,18428878834419729),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4140024389740847,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L280S2O0
namespace FifthStrict.CloudRoute.Crop.P113L280S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,2,10,3,1,7,2,0,4,1,1,9,1,0,0] [0],.land 113 280 3 0,.corner [1,72057594037927936,7,0,9,5,2,3,11,7,2,2,6,1,1,2,1,0,0] [0]],[0,1,-9,-4023317028133257,2,-4,18181658596762823]⟩
def localLedger : Ledger := fun key => if key = (113,280,3,0) then some [(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16318180760227669,18181658596762823),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4023317028133257,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L280S3O0
namespace FifthStrict.CloudRoute.Crop.P113L292S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(84448713164839505,84890853024341283),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,7,0] [0],.land 113 292 1 0],[0,1,-9,-4061339658779250]⟩
def localLedger : Ledger := fun key => if key = (113,292,1,0) then some [(70742377520284405,73100456770960552),(84448713164839505,84890853024341283),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4061339658779250,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L292S1O0
namespace FifthStrict.CloudRoute.Crop.P113L292S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,5,3,7,0] [0],.land 113 292 2 0],[0,1,-9,-4215387265617294]⟩
def localLedger : Ledger := fun key => if key = (113,292,2,0) then some [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10225422953944712,-9687242798473938),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4215387265617294,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L292S2O0
namespace FifthStrict.CloudRoute.Crop.P113L314S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,3,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 113 314 4 0],[0,1,-7,-12132922936405455]⟩
def localLedger : Ledger := fun key => if key = (113,314,4,0) then some [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12132922936405455,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L314S4O0
namespace FifthStrict.CloudRoute.Crop.P113L314S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,3,1,11,4,0] [0],.land 113 314 7 0],[0,1,-7,-12676137755971660]⟩
def localLedger : Ledger := fun key => if key = (113,314,7,0) then some [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12676137755971660,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L314S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P113L230S0O0.localLedger,P113L230S0O0.packet,P113L230S0O0.box),(P113L250S0O0.localLedger,P113L250S0O0.packet,P113L250S0O0.box),(P113L250S3O0.localLedger,P113L250S3O0.packet,P113L250S3O0.box),(P113L250S10O0.localLedger,P113L250S10O0.packet,P113L250S10O0.box),(P113L250S12O0.localLedger,P113L250S12O0.packet,P113L250S12O0.box),(P113L250S13O0.localLedger,P113L250S13O0.packet,P113L250S13O0.box),(P113L268S0O0.localLedger,P113L268S0O0.packet,P113L268S0O0.box),(P113L268S1O0.localLedger,P113L268S1O0.packet,P113L268S1O0.box),(P113L280S0O0.localLedger,P113L280S0O0.packet,P113L280S0O0.box),(P113L280S1O0.localLedger,P113L280S1O0.packet,P113L280S1O0.box),(P113L280S2O0.localLedger,P113L280S2O0.packet,P113L280S2O0.box),(P113L280S3O0.localLedger,P113L280S3O0.packet,P113L280S3O0.box),(P113L292S1O0.localLedger,P113L292S1O0.packet,P113L292S1O0.box),(P113L292S2O0.localLedger,P113L292S2O0.packet,P113L292S2O0.box),(P113L314S4O0.localLedger,P113L314S4O0.packet,P113L314S4O0.box),(P113L314S7O0.localLedger,P113L314S7O0.packet,P113L314S7O0.box)]
private theorem batchOK_Part0113Block0004 : CropRoute.batchPackets batchRows_Part0113Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L230S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L230S0O0
namespace FifthStrict.CloudRoute.Crop.P113L250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L250S0O0
namespace FifthStrict.CloudRoute.Crop.P113L250S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L250S3O0
namespace FifthStrict.CloudRoute.Crop.P113L250S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L250S10O0
namespace FifthStrict.CloudRoute.Crop.P113L250S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L250S12O0
namespace FifthStrict.CloudRoute.Crop.P113L250S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L250S13O0
namespace FifthStrict.CloudRoute.Crop.P113L268S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L268S0O0
namespace FifthStrict.CloudRoute.Crop.P113L268S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L268S1O0
namespace FifthStrict.CloudRoute.Crop.P113L280S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L280S0O0
namespace FifthStrict.CloudRoute.Crop.P113L280S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L280S1O0
namespace FifthStrict.CloudRoute.Crop.P113L280S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L280S2O0
namespace FifthStrict.CloudRoute.Crop.P113L280S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L280S3O0
namespace FifthStrict.CloudRoute.Crop.P113L292S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L292S1O0
namespace FifthStrict.CloudRoute.Crop.P113L292S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L292S2O0
namespace FifthStrict.CloudRoute.Crop.P113L314S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L314S4O0
namespace FifthStrict.CloudRoute.Crop.P113L314S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L314S7O0
