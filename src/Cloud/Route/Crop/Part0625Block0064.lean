import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L10849S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,8,10,1,11,4,0] [0],.land 625 10849 0 0],[0,1,-7,-12556703735005675]⟩
def localLedger : Ledger := fun key => if key = (625,10849,0,0) then some [(67205258644270184,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12556703735005675,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10849S0O0
namespace FifthStrict.CloudRoute.Crop.P625L10849S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,1,11,4,0] [0],.land 625 10849 1 0],[0,1,-7,-12302532101251930]⟩
def localLedger : Ledger := fun key => if key = (625,10849,1,0) then some [(67205258644270184,68384298269608258),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12302532101251930,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10849S1O0
namespace FifthStrict.CloudRoute.Crop.P625L10849S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10849 2 0,.corner [1,72057594037927936,7,0,2,7,10,1,11,5,0] [0]],[0,1,-7,-8995002786374132]⟩
def localLedger : Ledger := fun key => if key = (625,10849,2,0) then some [(66026219018932111,68384298269608258),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8995002786374132),(5439393586742556,6799241983428195),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10849S2O0
namespace FifthStrict.CloudRoute.Crop.P625L10877S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,7479166181771014),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,10,11,3,4,2,0,3,1,1,6,1,0,0] [0],.land 625 10877 0 0],[0,1,-7,-12352105564222203]⟩
def localLedger : Ledger := fun key => if key = (625,10877,0,0) then some [(69563337894946331,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12352105564222203,-10763603109415486),(6799241983428195,7479166181771014),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10877S0O0
namespace FifthStrict.CloudRoute.Crop.P625L10877S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,11,3,4,2,2,5,1,1,11,1,0,0] [0],.land 625 10877 1 0],[0,1,-7,-12620432912324699]⟩
def localLedger : Ledger := fun key => if key = (625,10877,1,0) then some [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12620432912324699,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10877S1O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10933 4 0,.corner [1,72057594037927936,7,0,9,2,10,3,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-5830151831147074]⟩
def localLedger : Ledger := fun key => if key = (625,10933,4,0) then some [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-5830151831147074),(6799241983428195,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10933S4O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10933 5 0,.corner [1,72057594037927936,7,0,9,2,10,3,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-4618561033474546]⟩
def localLedger : Ledger := fun key => if key = (625,10933,5,0) then some [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4618561033474546),(6799241983428195,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10933S5O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10933 6 0,.corner [1,72057594037927936,8,0,9,2,7,10,3,11,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-4854471111171259]⟩
def localLedger : Ledger := fun key => if key = (625,10933,6,0) then some [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4854471111171259),(6799241983428195,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10933S6O0
namespace FifthStrict.CloudRoute.Crop.P625L10934S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10934 3 0,.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0]],[0,1,-7,-5666139379629525]⟩
def localLedger : Ledger := fun key => if key = (625,10934,3,0) then some [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5666139379629525),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10934S3O0
namespace FifthStrict.CloudRoute.Crop.P625L10934S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 10934 4 0,.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0]],[0,1,-7,-4465402617346930]⟩
def localLedger : Ledger := fun key => if key = (625,10934,4,0) then some [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4465402617346930),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L10934S4O0
namespace FifthStrict.CloudRoute.Crop.P625L11027S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,16658142859399078),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,3,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,11,3,5,12,1,1,0] [0],.corner [3,21669904125195520,6,2,7,11,5,12,0,0,35319424283983360,6,5,0,6,2,7,3,0,15068265628749056,5,0,2,7,11,5,0] [0],.corner [1,72057594037927936,6,0,2,7,11,5,12,1,1,0] [0],.corner [1,72057594037927936,7,0,2,7,11,5,4,12,1,1,0] [0],.corner [1,72057594037927936,5,0,2,7,11,5,0] [0]],[0,0,1,2,-8,6799241983428195,-2,339121272237863355,-2,338679132378361577,3,-6,17678029156913308,0,0,3,4,-5,-7534522176590841,0,-1,73689976583629588,0,-1,74279496396298625,0,-4,16488161809813373,5,-8,6799241983428195,-2,339121272237863355,-2,338679132378361577,5,-6,17678029156913308,-3,8842797190035550]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L11027S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11027S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,11,5,0] [0],.land 625 11027 1 0,.corner [1,72057594037927936,6,0,9,2,7,11,5,1,4,0] [0]],[0,1,2,-7,-8786805338768466,-5,-8554049942538735]⟩
def localLedger : Ledger := fun key => if key = (625,11027,1,0) then some [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8554049942538735,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8786805338768466),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L11027S1O0
namespace FifthStrict.CloudRoute.Crop.P625L11479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,27681606257315584,5,0,2,1,11,4,0,36310194421278464,5,0,9,2,11,4,0,8065793359333888,5,0,9,2,1,11,0] [12,0,0],.land 625 11479 0 0,.corner [1,72057594037927936,7,0,6,7,10,1,11,4,1,6,0] [0]],[0,1,-7,-15099198294558732,2,-5,-5487409164529729]⟩
def localLedger : Ledger := fun key => if key = (625,11479,0,0) then some [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(13598483966856391,16318180760227669),(-8610882487532389,-5487409164529729),(5439393586742556,10878787173485113),(-15099198294558732,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L11479S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11479S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,27681606257315584,5,0,2,1,11,4,0,36310194421278464,5,0,9,2,11,4,0,8065793359333888,5,0,9,2,1,11,0] [0],.land 625 11479 3 0,.corner [1,72057594037927936,6,0,9,2,1,11,5,1,5,0] [0]],[0,1,2,-7,-4793230082574364,-5,-8447365792261821]⟩
def localLedger : Ledger := fun key => if key = (625,11479,3,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(-8447365792261821,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4793230082574364),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L11479S3O0
namespace FifthStrict.CloudRoute.Crop.P625L11524S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 11524 0 0,.corner [1,72057594037927936,7,0,9,2,7,8,11,5,1,6,0] [0]],[0,1,-7,-10321294862236233]⟩
def localLedger : Ledger := fun key => if key = (625,11524,0,0) then some [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,9518938776799473),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L11524S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11628S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(21077650148627406,21757574346970226),(-10763603109415486,-8610882487532389),(19037877553598947,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,11218749272656522),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,11,5,0] [0],.corner [1,72057594037927936,7,0,2,7,8,11,1,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,7,8,11,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,0,6,2,7,8,11,3,4,2,0,4,1,1,6,1,0,0] [0],.land 625 11628 0 0],[0,1,2,-3,10611356628042660,-2,321877817717294032,3,4,0,-7,-14247727572881734,-7,-17018497708043186,-5,-10166328521074207]⟩
def localLedger : Ledger := fun key => if key = (625,11628,0,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(21077650148627406,21757574346970226),(-10166328521074207,-8610882487532389),(19037877553598947,21757574346970226),(-17018497708043186,-14247727572881734),(10878787173485113,11218749272656522),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P625L11628S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0064 : List (Ledger × CropRoute.Packet × Box) := [(P625L10849S0O0.localLedger,P625L10849S0O0.packet,P625L10849S0O0.box),(P625L10849S1O0.localLedger,P625L10849S1O0.packet,P625L10849S1O0.box),(P625L10849S2O0.localLedger,P625L10849S2O0.packet,P625L10849S2O0.box),(P625L10877S0O0.localLedger,P625L10877S0O0.packet,P625L10877S0O0.box),(P625L10877S1O0.localLedger,P625L10877S1O0.packet,P625L10877S1O0.box),(P625L10933S4O0.localLedger,P625L10933S4O0.packet,P625L10933S4O0.box),(P625L10933S5O0.localLedger,P625L10933S5O0.packet,P625L10933S5O0.box),(P625L10933S6O0.localLedger,P625L10933S6O0.packet,P625L10933S6O0.box),(P625L10934S3O0.localLedger,P625L10934S3O0.packet,P625L10934S3O0.box),(P625L10934S4O0.localLedger,P625L10934S4O0.packet,P625L10934S4O0.box),(P625L11027S0O0.localLedger,P625L11027S0O0.packet,P625L11027S0O0.box),(P625L11027S1O0.localLedger,P625L11027S1O0.packet,P625L11027S1O0.box),(P625L11479S0O0.localLedger,P625L11479S0O0.packet,P625L11479S0O0.box),(P625L11479S3O0.localLedger,P625L11479S3O0.packet,P625L11479S3O0.box),(P625L11524S0O0.localLedger,P625L11524S0O0.packet,P625L11524S0O0.box),(P625L11628S0O0.localLedger,P625L11628S0O0.packet,P625L11628S0O0.box)]
private theorem batchOK_Part0625Block0064 : CropRoute.batchPackets batchRows_Part0625Block0064 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L10849S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10849S0O0
namespace FifthStrict.CloudRoute.Crop.P625L10849S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10849S1O0
namespace FifthStrict.CloudRoute.Crop.P625L10849S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10849S2O0
namespace FifthStrict.CloudRoute.Crop.P625L10877S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10877S0O0
namespace FifthStrict.CloudRoute.Crop.P625L10877S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10877S1O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10933S4O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10933S5O0
namespace FifthStrict.CloudRoute.Crop.P625L10933S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10933S6O0
namespace FifthStrict.CloudRoute.Crop.P625L10934S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10934S3O0
namespace FifthStrict.CloudRoute.Crop.P625L10934S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L10934S4O0
namespace FifthStrict.CloudRoute.Crop.P625L11027S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11027S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11027S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11027S1O0
namespace FifthStrict.CloudRoute.Crop.P625L11479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11479S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11479S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11479S3O0
namespace FifthStrict.CloudRoute.Crop.P625L11524S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11524S0O0
namespace FifthStrict.CloudRoute.Crop.P625L11628S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0064 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0064 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L11628S0O0
