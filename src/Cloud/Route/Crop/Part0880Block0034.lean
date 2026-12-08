import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L18027S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(19037877553598947,20397725950284586),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32048899068455168,6,2,10,11,1,4,0,0,40008694969472768,7,2,10,11,1,4,12,0,0] [0],.land 880 18027 0 0,.corner [1,72057594037927936,7,0,2,7,10,11,1,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-10866677174231099,-5,-11929905709235176]⟩
def localLedger : Ledger := fun key => if key = (880,18027,0,0) then some [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(19037877553598947,20397725950284586),(-11929905709235176,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10866677174231099),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L18027S0O0
namespace FifthStrict.CloudRoute.Crop.P880L18027S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,48309186587637760,6,2,10,11,1,4,0,0,16413364298448384,6,2,7,11,1,12,0,0,7335043151841792,6,2,7,11,1,8,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L18027S1O0
namespace FifthStrict.CloudRoute.Crop.P880L18048S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,22985997618908928,4,0,2,10,11,0,49071596419019008,6,2,10,11,1,4,0,0] [0],.land 880 18048 0 0],[0,1,-5,-12375270639553517]⟩
def localLedger : Ledger := fun key => if key = (880,18048,0,0) then some [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12375270639553517,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L18048S0O0
namespace FifthStrict.CloudRoute.Crop.P880L18048S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,11,5,0] [6,8,0,0,0],.land 880 18048 1 0],[0,1,-5,-12367000589485784]⟩
def localLedger : Ledger := fun key => if key = (880,18048,1,0) then some [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12367000589485784,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L18048S1O0
namespace FifthStrict.CloudRoute.Crop.P880L18308S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,3,0] [0],.land 880 18308 4 0],[0,1,-5,-8075208495182254]⟩
def localLedger : Ledger := fun key => if key = (880,18308,4,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8075208495182254,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L18308S4O0
namespace FifthStrict.CloudRoute.Crop.P880L18308S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,11,1,8,5,1,3,0] [0],.land 880 18308 5 0],[0,1,-5,-8461561858863233]⟩
def localLedger : Ledger := fun key => if key = (880,18308,5,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8461561858863233,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L18308S5O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,18017991256084717),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,1,12,0] [0],.land 880 20189 0 0,.corner [1,72057594037927936,8,0,6,2,7,10,11,1,12,1,6,0] [0]],[0,1,2,-9,-2391213964326069,-7,-12859136662942262]⟩
def localLedger : Ledger := fun key => if key = (880,20189,0,0) then some [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,18017991256084717),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-12859136662942262,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2391213964326069)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20189S0O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,11,1,8,5,12,1,1,0] [0],.land 880 20189 11 0,.corner [1,72057594037927936,9,0,2,7,10,11,3,8,5,12,2,1,6,1,1,7,1,2,2,5,1,1,11,1,0,0,0] [0]],[0,1,2,-7,-8738818584018908,-5,-10328425681742228]⟩
def localLedger : Ledger := fun key => if key = (880,20189,11,0) then some [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10328425681742228,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8738818584018908),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20189S11O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,11,1,8,5,12,1,1,0] [0],.land 880 20189 13 0,.corner [1,72057594037927936,8,0,2,7,10,11,3,8,5,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,-8665662111671901,-5,-10701051353183041]⟩
def localLedger : Ledger := fun key => if key = (880,20189,13,0) then some [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10701051353183041,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8665662111671901),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20189S13O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,3,12,0] [0],.land 880 20190 0 0],[0,1,0,-9,-2803727837522518,-7,-12699808675613119]⟩
def localLedger : Ledger := fun key => if key = (880,20190,0,0) then some [(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12699808675613119,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2803727837522518)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S0O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,1,12,0] [0],.land 880 20190 1 0],[0,1,0,-9,-2654225623716387,-7,-12535995823631055]⟩
def localLedger : Ledger := fun key => if key = (880,20190,1,0) then some [(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12535995823631055,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2654225623716387)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S1O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,3,12,1,1,0] [0],.land 880 20190 2 0],[0,1,0,-9,-2554502237023537,-7,-12595010272572178]⟩
def localLedger : Ledger := fun key => if key = (880,20190,2,0) then some [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12595010272572178,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2554502237023537)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S2O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,11,3,12,1,1,0] [0],.land 880 20190 4 0,.corner [1,72057594037927936,8,0,6,2,7,10,11,3,12,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,-9,-2281595628819931,-7,-12878447377568487]⟩
def localLedger : Ledger := fun key => if key = (880,20190,4,0) then some [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12878447377568487,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2281595628819931)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S4O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,11,1,12,1,3,0] [0],.land 880 20190 12 0],[0,1,-5,-10762942341278158]⟩
def localLedger : Ledger := fun key => if key = (880,20190,12,0) then some [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10762942341278158,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S12O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,11,8,5,2,0,3,1,1,2,1,0,0] [0],.land 880 20190 33 0,.corner [1,72057594037927936,8,0,9,2,7,10,11,8,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-7,-8828674403784204,-5,-10545583491166510]⟩
def localLedger : Ledger := fun key => if key = (880,20190,33,0) then some [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10545583491166510,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8828674403784204),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20190S33O0
namespace FifthStrict.CloudRoute.Crop.P880L20229S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,11,2,0,3,1,1,0,1,0,0] [0],.land 880 20229 3 0,.corner [1,72057594037927936,7,0,2,7,3,11,5,12,2,1,5,1,1,7,1,0,0] [0]],[0,1,2,-7,-8817308038900661,-5,-10544346982852819]⟩
def localLedger : Ledger := fun key => if key = (880,20229,3,0) then some [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10544346982852819,-8610882487532389),(16318180760227669,19037877553598947),(-10763603109415486,-8817308038900661),(5439393586742556,6799241983428195),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P880L20229S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0034 : List (Ledger × CropRoute.Packet × Box) := [(P880L18027S0O0.localLedger,P880L18027S0O0.packet,P880L18027S0O0.box),(P880L18027S1O0.localLedger,P880L18027S1O0.packet,P880L18027S1O0.box),(P880L18048S0O0.localLedger,P880L18048S0O0.packet,P880L18048S0O0.box),(P880L18048S1O0.localLedger,P880L18048S1O0.packet,P880L18048S1O0.box),(P880L18308S4O0.localLedger,P880L18308S4O0.packet,P880L18308S4O0.box),(P880L18308S5O0.localLedger,P880L18308S5O0.packet,P880L18308S5O0.box),(P880L20189S0O0.localLedger,P880L20189S0O0.packet,P880L20189S0O0.box),(P880L20189S11O0.localLedger,P880L20189S11O0.packet,P880L20189S11O0.box),(P880L20189S13O0.localLedger,P880L20189S13O0.packet,P880L20189S13O0.box),(P880L20190S0O0.localLedger,P880L20190S0O0.packet,P880L20190S0O0.box),(P880L20190S1O0.localLedger,P880L20190S1O0.packet,P880L20190S1O0.box),(P880L20190S2O0.localLedger,P880L20190S2O0.packet,P880L20190S2O0.box),(P880L20190S4O0.localLedger,P880L20190S4O0.packet,P880L20190S4O0.box),(P880L20190S12O0.localLedger,P880L20190S12O0.packet,P880L20190S12O0.box),(P880L20190S33O0.localLedger,P880L20190S33O0.packet,P880L20190S33O0.box),(P880L20229S3O0.localLedger,P880L20229S3O0.packet,P880L20229S3O0.box)]
private theorem batchOK_Part0880Block0034 : CropRoute.batchPackets batchRows_Part0880Block0034 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L18027S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18027S0O0
namespace FifthStrict.CloudRoute.Crop.P880L18027S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18027S1O0
namespace FifthStrict.CloudRoute.Crop.P880L18048S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18048S0O0
namespace FifthStrict.CloudRoute.Crop.P880L18048S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18048S1O0
namespace FifthStrict.CloudRoute.Crop.P880L18308S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18308S4O0
namespace FifthStrict.CloudRoute.Crop.P880L18308S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L18308S5O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20189S0O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20189S11O0
namespace FifthStrict.CloudRoute.Crop.P880L20189S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20189S13O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S0O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S1O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S2O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S4O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S12O0
namespace FifthStrict.CloudRoute.Crop.P880L20190S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20190S33O0
namespace FifthStrict.CloudRoute.Crop.P880L20229S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0034 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0034 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L20229S3O0
