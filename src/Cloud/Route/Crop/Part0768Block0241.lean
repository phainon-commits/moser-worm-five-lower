import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L31062S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,4,1,1,0] [0],.land 768 31062 11 0],[0,1,0,-9,-168218453281542,-5,-7213770767097931]⟩
def localLedger : Ledger := fun key => if key = (768,31062,11,0) then some [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7213770767097931,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,-168218453281542)] else (none)
end FifthStrict.CloudRoute.Crop.P768L31062S11O0
namespace FifthStrict.CloudRoute.Crop.P768L31177S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,1,11,3,4,0,9,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L31177S6O0
namespace FifthStrict.CloudRoute.Crop.P768L31177S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 31177 7 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,5,1,3,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,5,1,4,0] [0]],[0,1,-9,-1356955464429001,2,-7,-5455214552089524]⟩
def localLedger : Ledger := fun key => if key = (768,31177,7,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5455214552089524),(-4079545190056918,-2719696793371279),(-4305441243766195,-1356955464429001)] else (none)
end FifthStrict.CloudRoute.Crop.P768L31177S7O0
namespace FifthStrict.CloudRoute.Crop.P768L31609S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-8159090380113836,-7479166181771017),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,5,0] [0],.corner [1,72057594037927936,4,0,2,7,1,0] [0],.land 768 31609 0 0],[0,1,2,-7,-12254061840046378,-5,-12385448774711374]⟩
def localLedger : Ledger := fun key => if key = (768,31609,0,0) then some [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12385448774711374,-10763603109415486),(-8159090380113836,-7479166181771017),(-12254061840046378,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L31609S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32001S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4759469388399738),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,39986605088496640,6,2,7,1,5,4,0,0,5112486590420480,6,7,1,4,0,6,2,0,26958502359010816,7,7,1,3,5,4,0,2,0] [0],.corner [2,19146180856904960,5,0,2,7,1,12,0,52911413181022976,6,2,7,1,5,4,0,0] [0],.corner [1,72057594037927936,5,0,2,7,1,12,0] [0],.land 768 32001 6 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,1,2,3,2,-9,-1885828661053836,4,-7,-9558933443650300,-7,-9842953494582377,0,-6,-5007989094693124,-5,-8853720182319908,-4,-11346156331294816]⟩
def localLedger : Ledger := fun key => if key = (768,32001,6,0) then some [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11346156331294816,-10878787173485114),(-8853720182319908,-8610882487532389),(-5439393586742557,-5007989094693124),(-9842953494582377,-9558933443650300),(-2719696793371279,-1359848396685640),(-2152720621883098,-1885828661053836)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32001S6O0
namespace FifthStrict.CloudRoute.Crop.P768L32001S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4759469388399738),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,39986605088496640,6,2,7,1,5,4,0,0,5112486590420480,6,7,1,4,0,6,2,0,26958502359010816,7,7,1,3,5,4,0,2,0] [0],.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [12,0,6,0,0],.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [0],.land 768 32001 7 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,1,2,3,2,-9,-1692042011679816,2,-8,-26223920198223,4,-7,-9340034722754061,-7,-9899965462985185,-5,-9071519304331128,-4,-11773271955347111]⟩
def localLedger : Ledger := fun key => if key = (768,32001,7,0) then some [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11773271955347111,-10878787173485114),(-9071519304331128,-8610882487532389),(-5439393586742557,-4759469388399738),(-9899965462985185,-9340034722754061),(-1359848396685640,-26223920198223),(-2152720621883098,-1692042011679816)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32001S7O0
namespace FifthStrict.CloudRoute.Crop.P768L32002S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4759469388399738),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,7,1,5,0,6,2,0] [0],.corner [1,72057594037927936,5,0,2,7,1,12,0] [0],.land 768 32002 6 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,1,2,1,-9,-1364486924157845,3,-7,-9037591706754309,-7,-10107058988250190,-5,-9530560045421927]⟩
def localLedger : Ledger := fun key => if key = (768,32002,6,0) then some [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9530560045421927,-8610882487532389),(-5439393586742557,-4759469388399738),(-10107058988250190,-9037591706754309),(-2719696793371279,-1359848396685640),(-2152720621883098,-1364486924157845)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32002S6O0
namespace FifthStrict.CloudRoute.Crop.P768L32002S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4759469388399738),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [0],.land 768 32002 7 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,0,1,0,-9,-1229525212252627,2,-7,-8877517202750933,-7,-10109434006549680,-5,-9703830456621468]⟩
def localLedger : Ledger := fun key => if key = (768,32002,7,0) then some [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9703830456621468,-8610882487532389),(-5439393586742557,-4759469388399738),(-10109434006549680,-8877517202750933),(-1359848396685640,0),(-2152720621883098,-1229525212252627)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32002S7O0
namespace FifthStrict.CloudRoute.Crop.P768L32274S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12918559768513574),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,1,8,4,2,0,3,1,1,2,1,0,0] [0],.land 768 32274 0 0],[0,1,-5,-10002077558920393]⟩
def localLedger : Ledger := fun key => if key = (768,32274,0,0) then some [(71921417145622478,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10002077558920393,-8610882487532389),(-13598483966856393,-12918559768513574),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32274S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,2,1,8,12,2,0,4,1,1,5,1,0,0] [0],.land 768 32345 0 0],[0,1,-5,-10111600778402401]⟩
def localLedger : Ledger := fun key => if key = (768,32345,0,0) then some [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10111600778402401,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32345S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,2,10,1,8,12,2,0,4,1,1,5,1,0,0] [0],.land 768 32345 1 0],[0,1,-5,-10536776612023194]⟩
def localLedger : Ledger := fun key => if key = (768,32345,1,0) then some [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10536776612023194,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32345S1O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,1,11,8,2,2,5,1,1,2,1,0,0] [0],.land 768 32345 2 0],[0,1,-5,-12104079002088013]⟩
def localLedger : Ledger := fun key => if key = (768,32345,2,0) then some [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12104079002088013,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32345S2O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,2,1,8,0] [0],.land 768 32345 3 0],[0,1,-5,-12104051620202279]⟩
def localLedger : Ledger := fun key => if key = (768,32345,3,0) then some [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12104051620202279,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32345S3O0
namespace FifthStrict.CloudRoute.Crop.P768L32354S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60946207892700928,5,0,2,1,8,4,0,11111386145227008,5,0,6,2,1,8,0] [0],.land 768 32354 3 0,.corner [1,72057594037927936,8,0,5,6,2,1,11,8,12,2,2,6,1,1,2,1,0,0] [0],.corner [2,60946207892700928,5,0,2,1,8,4,0,11111386145227008,5,0,6,2,1,8,0] [6,2,0,0,0]],[0,1,2,-9,-708504852226045,0,-7,-12287045483141298,-6,-12494993611471593,3,-4,-12003322309496658]⟩
def localLedger : Ledger := fun key => if key = (768,32354,3,0) then some [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-12003322309496658),(-9149062643003164,-8610882487532389),(-12494993611471593,-10878787173485114),(-12916323731298583,-12287045483141298),(-2719696793371279,0),(-2152720621883098,-708504852226045)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32354S3O0
namespace FifthStrict.CloudRoute.Crop.P768L32361S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,2,6,10,1,8,12,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,4,5,2,1,8,0] [0],.land 768 32361 0 0],[0,1,2,-5,-10624581672662171,-4,-21419204135159104]⟩
def localLedger : Ledger := fun key => if key = (768,32361,0,0) then some [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-13598483966856393,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32361S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32361S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,1,0,0] [0],.land 768 32361 6 0],[0,1,-5,-14572490428634736]⟩
def localLedger : Ledger := fun key => if key = (768,32361,6,0) then some [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-14572490428634736,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P768L32361S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0241 : List (Ledger × CropRoute.Packet × Box) := [(P768L31062S11O0.localLedger,P768L31062S11O0.packet,P768L31062S11O0.box),(P768L31177S6O0.localLedger,P768L31177S6O0.packet,P768L31177S6O0.box),(P768L31177S7O0.localLedger,P768L31177S7O0.packet,P768L31177S7O0.box),(P768L31609S0O0.localLedger,P768L31609S0O0.packet,P768L31609S0O0.box),(P768L32001S6O0.localLedger,P768L32001S6O0.packet,P768L32001S6O0.box),(P768L32001S7O0.localLedger,P768L32001S7O0.packet,P768L32001S7O0.box),(P768L32002S6O0.localLedger,P768L32002S6O0.packet,P768L32002S6O0.box),(P768L32002S7O0.localLedger,P768L32002S7O0.packet,P768L32002S7O0.box),(P768L32274S0O0.localLedger,P768L32274S0O0.packet,P768L32274S0O0.box),(P768L32345S0O0.localLedger,P768L32345S0O0.packet,P768L32345S0O0.box),(P768L32345S1O0.localLedger,P768L32345S1O0.packet,P768L32345S1O0.box),(P768L32345S2O0.localLedger,P768L32345S2O0.packet,P768L32345S2O0.box),(P768L32345S3O0.localLedger,P768L32345S3O0.packet,P768L32345S3O0.box),(P768L32354S3O0.localLedger,P768L32354S3O0.packet,P768L32354S3O0.box),(P768L32361S0O0.localLedger,P768L32361S0O0.packet,P768L32361S0O0.box),(P768L32361S6O0.localLedger,P768L32361S6O0.packet,P768L32361S6O0.box)]
private theorem batchOK_Part0768Block0241 : CropRoute.batchPackets batchRows_Part0768Block0241 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L31062S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L31062S11O0
namespace FifthStrict.CloudRoute.Crop.P768L31177S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L31177S6O0
namespace FifthStrict.CloudRoute.Crop.P768L31177S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L31177S7O0
namespace FifthStrict.CloudRoute.Crop.P768L31609S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L31609S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32001S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32001S6O0
namespace FifthStrict.CloudRoute.Crop.P768L32001S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32001S7O0
namespace FifthStrict.CloudRoute.Crop.P768L32002S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32002S6O0
namespace FifthStrict.CloudRoute.Crop.P768L32002S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32002S7O0
namespace FifthStrict.CloudRoute.Crop.P768L32274S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32274S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32345S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32345S1O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32345S2O0
namespace FifthStrict.CloudRoute.Crop.P768L32345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32345S3O0
namespace FifthStrict.CloudRoute.Crop.P768L32354S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32354S3O0
namespace FifthStrict.CloudRoute.Crop.P768L32361S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32361S0O0
namespace FifthStrict.CloudRoute.Crop.P768L32361S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0241 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0241 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L32361S6O0
