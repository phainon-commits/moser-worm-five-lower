import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L5465S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0],.corner [1,72057594037927936,5,4,9,8,1,6,0] [0]],[0,1,-1,63668139768255964,1,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5465S14O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,8,1,6,0] [0],.corner [3,27928296287527936,5,9,2,10,1,4,0,33718346363722240,6,2,1,11,4,0,9,0,10410951386677760,6,7,8,10,1,11,4,0] [0],.land 256 5473 0 0],[0,1,2,-7,-14875527199209361,-5,-12051795453005974]⟩
def localLedger : Ledger := fun key => if key = (256,5473,0,0) then some [(63668139768255964,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12051795453005974,-8610882487532389),(-19037877553598949,-16318180760227671),(-14875527199209361,-12916323731298583),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5473S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,2,1,4,1,1,8,1,0,0] [0],.land 256 5473 1 0],[0,1,-7,-16853706313934087]⟩
def localLedger : Ledger := fun key => if key = (256,5473,1,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16853706313934087,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5473S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,4795891993505536,5,0,9,2,10,1,0,41386224683511296,5,9,2,10,1,4,0,25875477360911104,6,2,1,11,4,0,9,0] [0],.corner [1,72057594037927936,5,0,9,8,1,6,0] [0],.corner [2,42828909226784768,5,9,2,10,1,4,0,29228684811143168,6,2,1,11,4,0,9,0] [0],.corner [1,72057594037927936,7,0,9,8,1,11,6,4,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,6,4,2,1,4,1,1,2,1,0,0] [0]],[0,0,1,2,-5,-10763603109415486,-1,63668139768255964,-9,-5381801554707744,0,0,1,2,-5,-10763603109415486,-1,63668139768255964,-9,-5381801554707744,-6,-13598483966856393,0,0,3,-1,63668139768255964,-9,-5381801554707744,4,-6,-13598483966856393,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5473S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63078619955586927,63668139768255964),(155633230544625685,157401789982632795),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-4249526239642623,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,8,5,1,12,1,3,0] [0],.land 256 5586 0 0],[0,1,-7,-15965133137086962]⟩
def localLedger : Ledger := fun key => if key = (256,5586,0,0) then some [(63078619955586927,63668139768255964),(155633230544625685,157401789982632795),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-15965133137086962,-15069044353181680),(-4249526239642623,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5586S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-16145404664123229,-15069044353181680),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,478750722220800,4,4,9,2,1,0,36054740720764672,5,4,9,2,1,12,0,35524102594942464,5,4,7,8,10,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5586S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,8,10,1,12,2,1,4,1,1,8,1,0,0] [0],.corner [3,59734177607375360,4,4,9,2,1,0,576485136345088,5,4,9,2,1,12,0,11746931294207488,5,4,9,8,1,12,0] [0],.corner [3,60544763700669440,4,4,9,2,1,0,895541894059008,6,2,1,11,12,4,9,2,0,3,1,1,1,1,0,0,10617288443199488,5,4,9,2,1,12,0] [0],.corner [1,72057594037927936,8,4,9,7,2,8,10,1,12,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,4,9,7,8,1,0] [0]],[0,1,-2,160054629139643460,2,3,-8,-4419507289228328,4,-2,161823188577650570,-2,160938908858647015]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5586S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 5586 3 0,.corner [1,72057594037927936,9,4,9,7,8,2,10,1,6,12,2,1,5,1,1,7,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-7,-14191622809587863]⟩
def localLedger : Ledger := fun key => if key = (256,5586,3,0) then some [(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-14191622809587863),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5586S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5613S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,7,8,1,0] [0],.land 256 5613 3 0],[0,1,-7,-16907821567056571]⟩
def localLedger : Ledger := fun key => if key = (256,5613,3,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16907821567056571,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5613S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5613S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,2,8,5,10,1,2,0,4,1,1,9,1,0,0] [0],.land 256 5613 5 0],[0,1,-7,-16915211073325161]⟩
def localLedger : Ledger := fun key => if key = (256,5613,5,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16915211073325161,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5613S5O0
namespace FifthStrict.CloudRoute.Crop.P256L5614S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,8,5,10,1,12,1,1,0] [0],.land 256 5614 0 0],[0,1,-7,-17124828776109314]⟩
def localLedger : Ledger := fun key => if key = (256,5614,0,0) then some [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17124828776109314,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5614S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5614S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,7,8,10,1,12,2,1,4,1,1,8,1,0,0] [0],.land 256 5614 2 0],[0,1,-7,-17219674584261737]⟩
def localLedger : Ledger := fun key => if key = (256,5614,2,0) then some [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17219674584261737,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5614S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,32994537559136000,5,9,2,1,4,0,0,22202268579687424,5,9,2,10,1,4,0,16860787899104512,6,2,1,11,12,4,9,0] [0],.land 256 5635 0 0,.corner [1,72057594037927936,9,0,9,8,2,10,1,6,12,4,2,0,4,1,1,9,1,0,2,0,2,1,1,1,1,0,0] [0]],[0,1,2,-7,-13901526141750569,-5,-12902431747744011]⟩
def localLedger : Ledger := fun key => if key = (256,5635,0,0) then some [(62489100142917890,63668139768255964),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12902431747744011,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-13901526141750569),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5635S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,8,2,10,1,6,12,4,2,0,4,1,1,9,1,0,2,2,5,1,1,12,1,0,0] [0],.land 256 5635 1 0,.corner [1,72057594037927936,8,0,9,8,2,5,1,12,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,9,8,2,10,1,6,12,4,2,0,4,1,1,9,1,0,2,0,2,1,1,1,1,0,0] [0]],[0,1,2,-9,-2177718842406735,3,-7,-13836816981152629,-6,-18981726313156923]⟩
def localLedger : Ledger := fun key => if key = (256,5635,1,0) then some [(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-18981726313156923,-16318180760227671),(-15069044353181680,-13836816981152629),(-4419507289228328,-4079545190056918),(-3229080932824647,-2177718842406735)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5635S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,7,8,5,1,12,4,0,2,0,4,1,1,7,1,0,0] [0],.land 256 5635 2 0],[0,1,-7,-16347740947029850]⟩
def localLedger : Ledger := fun key => if key = (256,5635,2,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16347740947029850,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5635S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,32994537559136000,5,9,2,1,4,0,0,22202268579687424,5,9,2,10,1,4,0,16860787899104512,6,2,1,11,12,4,9,0] [0],.land 256 5635 3 0,.corner [1,72057594037927936,9,9,8,2,10,1,6,12,4,0,2,0,4,1,1,8,1,0,2,2,5,1,1,4,1,0,0] [0]],[0,1,2,-7,-13367515238670829,-5,-12729723385777965]⟩
def localLedger : Ledger := fun key => if key = (256,5635,3,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12729723385777965,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-13367515238670829),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5635S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P256L5465S14O0.localLedger,P256L5465S14O0.packet,P256L5465S14O0.box),(P256L5473S0O0.localLedger,P256L5473S0O0.packet,P256L5473S0O0.box),(P256L5473S1O0.localLedger,P256L5473S1O0.packet,P256L5473S1O0.box),(P256L5473S2O0.localLedger,P256L5473S2O0.packet,P256L5473S2O0.box),(P256L5586S0O0.localLedger,P256L5586S0O0.packet,P256L5586S0O0.box),(P256L5586S1O0.localLedger,P256L5586S1O0.packet,P256L5586S1O0.box),(P256L5586S2O0.localLedger,P256L5586S2O0.packet,P256L5586S2O0.box),(P256L5586S3O0.localLedger,P256L5586S3O0.packet,P256L5586S3O0.box),(P256L5613S3O0.localLedger,P256L5613S3O0.packet,P256L5613S3O0.box),(P256L5613S5O0.localLedger,P256L5613S5O0.packet,P256L5613S5O0.box),(P256L5614S0O0.localLedger,P256L5614S0O0.packet,P256L5614S0O0.box),(P256L5614S2O0.localLedger,P256L5614S2O0.packet,P256L5614S2O0.box),(P256L5635S0O0.localLedger,P256L5635S0O0.packet,P256L5635S0O0.box),(P256L5635S1O0.localLedger,P256L5635S1O0.packet,P256L5635S1O0.box),(P256L5635S2O0.localLedger,P256L5635S2O0.packet,P256L5635S2O0.box),(P256L5635S3O0.localLedger,P256L5635S3O0.packet,P256L5635S3O0.box)]
private theorem batchOK_Part0256Block0005 : CropRoute.batchPackets batchRows_Part0256Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L5465S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S14O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5473S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5473S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5473S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5473S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5586S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5586S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5586S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5586S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5586S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5613S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5613S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5613S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5613S5O0
namespace FifthStrict.CloudRoute.Crop.P256L5614S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5614S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5614S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5614S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5635S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5635S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5635S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5635S3O0
