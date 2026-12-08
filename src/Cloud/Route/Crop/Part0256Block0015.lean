import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L6865S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,68352251576156672,6,12,0,9,2,10,1,0,3705342461771264,5,0,2,8,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6865S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6865 6 0,.corner [1,72057594037927936,7,0,2,10,1,6,12,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-11137888987822933]⟩
def localLedger : Ledger := fun key => if key = (256,6865,6,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11137888987822933),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6865S6O0
namespace FifthStrict.CloudRoute.Crop.P256L6865S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6865 7 0,.corner [1,72057594037927936,7,0,2,10,1,6,12,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-11263583372558932]⟩
def localLedger : Ledger := fun key => if key = (256,6865,7,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11263583372558932),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6865S7O0
namespace FifthStrict.CloudRoute.Crop.P256L6887S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-16998104958570491,-16318180760227671),(-9956332876209325,-9687242798473938),(-13598483966856393,-12238635570170754),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,12,4,2,0,3,1,1,9,1,0,0] [0],.land 256 6887 0 0],[0,1,-7,-14288649080535875]⟩
def localLedger : Ledger := fun key => if key = (256,6887,0,0) then some [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-16998104958570491,-16318180760227671),(-9956332876209325,-9687242798473938),(-13598483966856393,-12238635570170754),(-14288649080535875,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6887S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7336S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 256 7336 2 0],[0,1,-7,-14144957591112962,0,-5,-6752930747884004]⟩
def localLedger : Ledger := fun key => if key = (256,7336,2,0) then some [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6752930747884004),(-16318180760227671,-13598483966856393),(-14144957591112962,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7336S2O0
namespace FifthStrict.CloudRoute.Crop.P256L7336S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 256 7336 3 0],[0,1,-7,-14460611646403628,0,-5,-6768140664833530]⟩
def localLedger : Ledger := fun key => if key = (256,7336,3,0) then some [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6768140664833530),(-16318180760227671,-13598483966856393),(-14460611646403628,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7336S3O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,2,1,0] [0],.corner [1,72057594037927936,7,0,9,8,2,5,1,11,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,9,8,2,5,1,11,6,0,1,1,0] [0],.land 256 7893 0 0],[0,1,2,3,-8,-4927571378594917,-7,-15077377813932166,-6,-17600657495459069,0,-4,-17501649640675015]⟩
def localLedger : Ledger := fun key => if key = (256,7893,0,0) then some [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-17501649640675015),(-13454503886769358,-12916323731298583),(-17600657495459069,-16318180760227671),(-15077377813932166,-12916323731298583),(-4927571378594917,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7893S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14703335830129920,6,12,0,9,2,10,1,2,0,3,1,1,0,1,0,0,37244479282045696,6,11,0,9,2,10,1,2,0,3,1,1,0,1,0,0,20109778925752320,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.land 256 7893 2 0],[0,1,-5,-14520686062553049]⟩
def localLedger : Ledger := fun key => if key = (256,7893,2,0) then some [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7893S2O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14703335830129920,6,12,0,9,2,10,1,2,0,3,1,1,0,1,0,0,37244479282045696,6,11,0,9,2,10,1,2,0,3,1,1,0,1,0,0,20109778925752320,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.land 256 7893 3 0],[0,1,-5,-14520686062553049]⟩
def localLedger : Ledger := fun key => if key = (256,7893,3,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7893S3O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14703335830129920,6,12,0,9,2,10,1,2,0,3,1,1,0,1,0,0,37244479282045696,6,11,0,9,2,10,1,2,0,3,1,1,0,1,0,0,20109778925752320,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.land 256 7893 5 0],[0,1,-5,-14520686062553049]⟩
def localLedger : Ledger := fun key => if key = (256,7893,5,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7893S5O0
namespace FifthStrict.CloudRoute.Crop.P256L7901S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [2,51394505058271744,6,9,2,10,1,4,0,0,20663088979656192,5,0,9,2,1,11,0] [0],.corner [1,72057594037927936,7,0,9,8,2,1,11,4,1,1,0] [0],.corner [1,72057594037927936,8,0,9,8,2,5,1,11,4,1,1,0] [0],.land 256 7901 0 0],[0,1,2,0,3,-8,-3877935067554214,-7,-16368300419760751,-6,-14787266734576065,-5,-13557998047358212,0,-4,-15189307036479100]⟩
def localLedger : Ledger := fun key => if key = (256,7901,0,0) then some [(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-15189307036479100),(-13557998047358212,-12916323731298583),(-14787266734576065,-13598483966856393),(-16368300419760751,-15069044353181680),(-3877935067554214,-2719696793371279),(-3498171010560034,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7901S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7901S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [2,51394505058271744,6,9,2,10,1,4,0,0,20663088979656192,5,0,9,2,1,11,0] [0],.corner [1,72057594037927936,5,0,9,8,5,1,0] [0],.land 256 7901 1 0],[0,1,2,-7,-16904545828831607,-5,-13740494712898370]⟩
def localLedger : Ledger := fun key => if key = (256,7901,1,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-13740494712898370,-12916323731298583),(-13598483966856393,-10878787173485114),(-16904545828831607,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7901S1O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 7955 0 0,.corner [2,36028797018964224,5,9,2,1,11,4,0,36028797018963712,5,0,2,10,1,4,0] [0]],[0,1,-5,-8704212924482193]⟩
def localLedger : Ledger := fun key => if key = (256,7955,0,0) then some [(60131020892241743,61310060517579817),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-8704212924482193),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7955S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,1,11,6,7,4,2,1,5,1,1,2,1,0,0] [0],.land 256 7955 1 0],[0,1,-5,-12861175892853536]⟩
def localLedger : Ledger := fun key => if key = (256,7955,1,0) then some [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12861175892853536,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7955S1O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,9,2,1,11,6,4,2,3,5,1,1,1,1,0,2,0,3,1,1,6,1,0,0] [0],.land 256 7955 7 0,.corner [1,72057594037927936,7,0,9,2,1,11,6,4,2,1,5,1,1,2,1,0,0] [0]],[0,1,2,-7,-8679877633823704,-5,-12620463176514195]⟩
def localLedger : Ledger := fun key => if key = (256,7955,7,0) then some [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12620463176514195,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8679877633823704),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7955S7O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,4,2,1,5,1,1,2,1,0,0] [0],.land 256 7955 9 0,.corner [1,72057594037927936,6,0,9,2,1,6,4,1,3,0] [0]],[0,1,2,-7,-8801307650144539,-5,-12506583354896654]⟩
def localLedger : Ledger := fun key => if key = (256,7955,9,0) then some [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12506583354896654,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8801307650144539),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L7955S9O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0015 : List (Ledger × CropRoute.Packet × Box) := [(P256L6865S5O0.localLedger,P256L6865S5O0.packet,P256L6865S5O0.box),(P256L6865S6O0.localLedger,P256L6865S6O0.packet,P256L6865S6O0.box),(P256L6865S7O0.localLedger,P256L6865S7O0.packet,P256L6865S7O0.box),(P256L6887S0O0.localLedger,P256L6887S0O0.packet,P256L6887S0O0.box),(P256L7336S2O0.localLedger,P256L7336S2O0.packet,P256L7336S2O0.box),(P256L7336S3O0.localLedger,P256L7336S3O0.packet,P256L7336S3O0.box),(P256L7893S0O0.localLedger,P256L7893S0O0.packet,P256L7893S0O0.box),(P256L7893S2O0.localLedger,P256L7893S2O0.packet,P256L7893S2O0.box),(P256L7893S3O0.localLedger,P256L7893S3O0.packet,P256L7893S3O0.box),(P256L7893S5O0.localLedger,P256L7893S5O0.packet,P256L7893S5O0.box),(P256L7901S0O0.localLedger,P256L7901S0O0.packet,P256L7901S0O0.box),(P256L7901S1O0.localLedger,P256L7901S1O0.packet,P256L7901S1O0.box),(P256L7955S0O0.localLedger,P256L7955S0O0.packet,P256L7955S0O0.box),(P256L7955S1O0.localLedger,P256L7955S1O0.packet,P256L7955S1O0.box),(P256L7955S7O0.localLedger,P256L7955S7O0.packet,P256L7955S7O0.box),(P256L7955S9O0.localLedger,P256L7955S9O0.packet,P256L7955S9O0.box)]
private theorem batchOK_Part0256Block0015 : CropRoute.batchPackets batchRows_Part0256Block0015 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L6865S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6865S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6865S6O0
namespace FifthStrict.CloudRoute.Crop.P256L6865S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6865S7O0
namespace FifthStrict.CloudRoute.Crop.P256L6887S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6887S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7336S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7336S2O0
namespace FifthStrict.CloudRoute.Crop.P256L7336S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7336S3O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7893S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7893S2O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7893S3O0
namespace FifthStrict.CloudRoute.Crop.P256L7893S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7893S5O0
namespace FifthStrict.CloudRoute.Crop.P256L7901S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7901S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7901S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7901S1O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7955S0O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7955S1O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7955S7O0
namespace FifthStrict.CloudRoute.Crop.P256L7955S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0015 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0015 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L7955S9O0
