import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L5026S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,29500373898141696,5,4,2,10,1,11,0,26002164160260352,4,4,2,10,1,0,4293692942411776,5,4,2,8,1,12,0,12261363037114112,5,4,2,8,1,11,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5026S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5075S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-22097536446141637,-21757574346970227),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,8,5,10,1,11,2,0,3,1,1,0,1,0,0] [0],.land 256 5075 0 0],[0,1,-7,-12676515337764418]⟩
def localLedger : Ledger := fun key => if key = (256,5075,0,0) then some [(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-22097536446141637,-21757574346970227),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12676515337764418,-10763603109415486),(-2719696793371279,-2379734694199870),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5075S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2310673877955840,5,4,2,10,1,11,0,40849954643906560,5,0,9,2,10,1,0,4301773617693952,5,4,9,2,10,1,0,24595191898371584,5,4,9,2,1,11,0] [0],.land 256 5454 1 0],[0,1,-5,-14655809904044852]⟩
def localLedger : Ledger := fun key => if key = (256,5454,1,0) then some [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5454S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2310673877955840,5,4,2,10,1,11,0,40849954643906560,5,0,9,2,10,1,0,4301773617693952,5,4,9,2,10,1,0,24595191898371584,5,4,9,2,1,11,0] [0],.land 256 5454 2 0,.corner [1,72057594037927936,6,0,9,2,10,1,6,1,5,0] [0]],[0,1,2,-7,-8968005688191882,-5,-14655818550956136]⟩
def localLedger : Ledger := fun key => if key = (256,5454,2,0) then some [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655818550956136,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8968005688191882),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5454S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2310673877955840,5,4,2,10,1,11,0,40849954643906560,5,0,9,2,10,1,0,4301773617693952,5,4,9,2,10,1,0,24595191898371584,5,4,9,2,1,11,0] [0],.corner [1,72057594037927936,5,0,9,8,10,1,0] [0],.land 256 5454 3 0],[0,1,2,-7,-17107413176206287,-5,-14655809904044852]⟩
def localLedger : Ledger := fun key => if key = (256,5454,3,0) then some [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-17107413176206287,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5454S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2310673877955840,5,4,2,10,1,11,0,40849954643906560,5,0,9,2,10,1,0,4301773617693952,5,4,9,2,10,1,0,24595191898371584,5,4,9,2,1,11,0] [0],.corner [1,72057594037927936,6,0,9,2,8,5,1,2,1,4,1,1,2,1,0,0] [0],.land 256 5454 4 0],[0,1,2,-7,-16530152584609043,-5,-14655809904044852]⟩
def localLedger : Ledger := fun key => if key = (256,5454,4,0) then some [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-10878787173485114,-5439393586742557),(-16530152584609043,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5454S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,8,2,5,1,11,2,0,4,1,1,9,1,0,0] [0],.land 256 5465 0 0],[0,1,-7,-16934479994546843]⟩
def localLedger : Ledger := fun key => if key = (256,5465,0,0) then some [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16934479994546843,-12916323731298583),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,8,2,10,1,6,1,6,0] [0],.land 256 5465 2 0,.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [10,0,0]],[0,1,2,-7,-8917525740688611,-5,-12151625484938000]⟩
def localLedger : Ledger := fun key => if key = (256,5465,2,0) then some [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12151625484938000,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8917525740688611),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,8,5,1,2,1,4,1,1,2,1,0,0] [0],.land 256 5465 4 0,.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0]],[0,1,-7,-15823236602331534,2,-5,-10050686891282437]⟩
def localLedger : Ledger := fun key => if key = (256,5465,4,0) then some [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10050686891282437),(-13598483966856393,-10878787173485114),(-15823236602331534,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,10,1,6,1,5,0] [0],.land 256 5465 7 0,.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0]],[0,1,2,-7,-9650194386499336,-5,-10876849544781434]⟩
def localLedger : Ledger := fun key => if key = (256,5465,7,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10876849544781434,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9650194386499336),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S7O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,10,1,6,1,5,0] [0],.land 256 5465 8 0,.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0]],[0,1,2,-7,-9768241298780090,-5,-10750450436775743]⟩
def localLedger : Ledger := fun key => if key = (256,5465,8,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10750450436775743,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9768241298780090),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S8O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,7,8,5,10,1,2,0,4,1,1,9,1,0,0] [0],.land 256 5465 9 0],[0,1,-7,-17202359144414423]⟩
def localLedger : Ledger := fun key => if key = (256,5465,9,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17202359144414423,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S9O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0],.corner [1,72057594037927936,8,7,8,2,10,1,11,6,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,7,8,10,1,6,4,0] [0]],[0,0,0,1,0,-5,-10763603109415486,-9,-4843621399236970,-9,-5381801554707744,-1,63668139768255964,0,2,-1,63668139768255964,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L5465S10O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,7,8,1,6,0] [0],.corner [2,45565081132327424,5,4,9,2,10,1,0,26492512905600512,5,4,9,2,1,11,0] [0],.corner [3,38101751686268416,5,4,9,2,10,1,0,16838112416383488,5,4,9,2,1,11,0,17117729935276032,6,0,7,8,10,1,11,0] [0],.corner [3,16677357242969344,6,7,8,10,1,11,4,0,38351551378559232,5,4,9,2,10,1,0,17028685416399360,5,4,9,2,1,11,0] [0],.corner [3,26285642610163712,5,4,7,8,10,1,0,18043274348838656,5,4,9,2,10,1,0,27728677078925568,5,4,9,2,1,11,0] [2,6,0,0,0],.land 256 5465 11 0],[0,1,1,1,1,1,1,1,2,-4,-20397725950284588,-9,-4574531321501583,-8,-3399620991714099,1,3,-8,-3399620991714099,-2,164476027734661235,-1,64847179393594037,-9,-4843621399236970,-9,-5381801554707744,1,-5,-10641749034153738,-1,63668139768255964,4,-2,166244587172668345,5,-7,-14939815543458120,-5,-12672615580775086]⟩
def localLedger : Ledger := fun key => if key = (256,5465,11,0) then some [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12672615580775086,-8610882487532389),(-19037877553598949,-16318180760227671),(-14939815543458120,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S11O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,8,5,10,1,2,0,3,1,1,9,1,0,0] [2,10,0,8,0,0,0],.land 256 5465 12 0],[0,1,-7,-16853712078541610]⟩
def localLedger : Ledger := fun key => if key = (256,5465,12,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-16853712078541610,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S12O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,8,5,1,2,1,4,1,1,2,1,0,0] [0],.land 256 5465 13 0],[0,1,-7,-16505064292092858]⟩
def localLedger : Ledger := fun key => if key = (256,5465,13,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-16505064292092858,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L5465S13O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P256L5026S4O0.localLedger,P256L5026S4O0.packet,P256L5026S4O0.box),(P256L5075S0O0.localLedger,P256L5075S0O0.packet,P256L5075S0O0.box),(P256L5454S1O0.localLedger,P256L5454S1O0.packet,P256L5454S1O0.box),(P256L5454S2O0.localLedger,P256L5454S2O0.packet,P256L5454S2O0.box),(P256L5454S3O0.localLedger,P256L5454S3O0.packet,P256L5454S3O0.box),(P256L5454S4O0.localLedger,P256L5454S4O0.packet,P256L5454S4O0.box),(P256L5465S0O0.localLedger,P256L5465S0O0.packet,P256L5465S0O0.box),(P256L5465S2O0.localLedger,P256L5465S2O0.packet,P256L5465S2O0.box),(P256L5465S4O0.localLedger,P256L5465S4O0.packet,P256L5465S4O0.box),(P256L5465S7O0.localLedger,P256L5465S7O0.packet,P256L5465S7O0.box),(P256L5465S8O0.localLedger,P256L5465S8O0.packet,P256L5465S8O0.box),(P256L5465S9O0.localLedger,P256L5465S9O0.packet,P256L5465S9O0.box),(P256L5465S10O0.localLedger,P256L5465S10O0.packet,P256L5465S10O0.box),(P256L5465S11O0.localLedger,P256L5465S11O0.packet,P256L5465S11O0.box),(P256L5465S12O0.localLedger,P256L5465S12O0.packet,P256L5465S12O0.box),(P256L5465S13O0.localLedger,P256L5465S13O0.packet,P256L5465S13O0.box)]
private theorem batchOK_Part0256Block0004 : CropRoute.batchPackets batchRows_Part0256Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L5026S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5026S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5075S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5075S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5454S1O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5454S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5454S3O0
namespace FifthStrict.CloudRoute.Crop.P256L5454S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5454S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S0O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S2O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S4O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S7O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S8O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S9O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S10O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S11O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S12O0
namespace FifthStrict.CloudRoute.Crop.P256L5465S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L5465S13O0
