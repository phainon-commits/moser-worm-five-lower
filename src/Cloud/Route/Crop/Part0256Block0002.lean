import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L4671S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,7,8,5,1,0] [0],.land 256 4671 0 0],[0,1,-7,-14282076707383675]⟩
def localLedger : Ledger := fun key => if key = (256,4671,0,0) then some [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14282076707383675,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4671S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4671S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,2,1,6,0] [0],.land 256 4671 3 0],[0,1,0,-7,-9094092786815388,-5,-9464139516965586]⟩
def localLedger : Ledger := fun key => if key = (256,4671,3,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9464139516965586,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9094092786815388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4671S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,157401789982632795),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-10763603109415486,-9687242798473938),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,4,7,8,1,0] [0],.corner [1,72057594037927936,5,4,7,8,2,1,0] [0],.corner [1,72057594037927936,4,4,8,1,6,0] [0],.corner [1,72057594037927936,5,4,7,8,1,11,0] [0],.corner [1,72057594037927936,6,4,7,8,2,1,11,1,1,0] [0]],[0,1,2,-7,-13992684042240132,0,-2,156517510263629240,-4,-22097536446141637,3,-1,60131020892241743,0,4,5,-7,-13992684042240132,0,-2,156517510263629240,-4,-22097536446141637,3,-1,60131020892241743,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L4677S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,51988190169651456,4,4,8,1,6,0,3124267224458752,6,7,8,10,1,12,4,0,16945136643817728,6,7,8,10,1,11,4,0] [6,0,0],.corner [1,72057594037927936,4,4,8,1,6,0] [1,0,0],.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,4,7,8,2,1,11,1,1,0] [0],.land 256 4677 1 0],[0,1,-1,60131020892241743,2,2,3,2,-2,156517510263629240,-4,-22097536446141637,-4,-22437498545313047,1,-1,60131020892241743,-3,5305678314021330,2,-2,157401789982632795,2,4,-7,-13123345919545490,2,-5,-9226518071410471,-5,-10149886419266633]⟩
def localLedger : Ledger := fun key => if key = (256,4677,1,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10149886419266633,-9226518071410471),(-20397725950284588,-19037877553598949),(-13123345919545490,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S1O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,7,8,1,0] [0],.land 256 4677 2 0,.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0]],[0,1,-7,-14379378238340910,2,-5,-8795375869003337]⟩
def localLedger : Ledger := fun key => if key = (256,4677,2,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8795375869003337),(-19037877553598949,-17678029156913310),(-14379378238340910,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S2O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,7,8,1,0] [0],.land 256 4677 3 0,.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0]],[0,1,-7,-14379378238340910,2,-5,-8795375869003337]⟩
def localLedger : Ledger := fun key => if key = (256,4677,3,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8795375869003337),(-19037877553598949,-17678029156913310),(-14379378238340910,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,8,1,0] [0],.land 256 4677 4 0,.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0]],[0,1,-7,-14486402500461683,2,-5,-9265203631921614]⟩
def localLedger : Ledger := fun key => if key = (256,4677,4,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9265203631921614),(-17678029156913310,-16318180760227671),(-14486402500461683,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S4O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,8,5,1,0] [0],.land 256 4677 5 0,.corner [2,53757944531363840,4,4,8,1,6,0,18299649506564096,4,0,2,1,4,0] [0]],[0,1,-7,-14486402500461683,2,-5,-9265202911345673]⟩
def localLedger : Ledger := fun key => if key = (256,4677,5,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9265202911345673),(-17678029156913310,-16318180760227671),(-14486402500461683,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S5O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,1,6,0] [0],.land 256 4677 6 0],[0,1,-5,-10401597286183982]⟩
def localLedger : Ledger := fun key => if key = (256,4677,6,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10401597286183982,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S6O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,2,1,6,0] [0],.land 256 4677 7 0],[0,1,-5,-10401597286183982]⟩
def localLedger : Ledger := fun key => if key = (256,4677,7,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10401597286183982,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4677S7O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(2652839157010665,3537118876014220),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,8,5,1,12,0] [0],.land 256 4684 0 0],[0,1,-7,-14401325540332982]⟩
def localLedger : Ledger := fun key => if key = (256,4684,0,0) then some [(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(2652839157010665,3537118876014220),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-14401325540332982,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,12,0] [0],.land 256 4684 2 0],[0,1,-5,-10727839484342582]⟩
def localLedger : Ledger := fun key => if key = (256,4684,2,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10727839484342582,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S2O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,2,8,5,1,12,2,0,3,1,1,2,1,0,0] [0],.land 256 4684 3 0,.corner [1,72057594037927936,5,9,2,10,1,12,0] [0]],[0,1,2,-9,-465087093806521,-7,-14904644952384148]⟩
def localLedger : Ledger := fun key => if key = (256,4684,3,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14904644952384148,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-465087093806521)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,7,2,8,10,1,12,2,1,4,1,1,2,1,0,0] [0],.land 256 4684 4 0],[0,1,-7,-14051408819653222]⟩
def localLedger : Ledger := fun key => if key = (256,4684,4,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14051408819653222,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S4O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,12,0] [0],.land 256 4684 5 0,.corner [1,72057594037927936,6,4,2,10,1,6,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-7,-11276603459225646,-5,-10182516259574827]⟩
def localLedger : Ledger := fun key => if key = (256,4684,5,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10182516259574827,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-11276603459225646),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S5O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,8,1,12,0] [0],.land 256 4684 6 0,.corner [1,72057594037927936,5,9,2,10,1,12,0] [12,0,0]],[0,1,2,-9,-1017043220105466,-7,-14065083189273799]⟩
def localLedger : Ledger := fun key => if key = (256,4684,6,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14065083189273799,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1017043220105466)] else (none)
end FifthStrict.CloudRoute.Crop.P256L4684S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P256L4671S0O0.localLedger,P256L4671S0O0.packet,P256L4671S0O0.box),(P256L4671S3O0.localLedger,P256L4671S3O0.packet,P256L4671S3O0.box),(P256L4677S0O0.localLedger,P256L4677S0O0.packet,P256L4677S0O0.box),(P256L4677S1O0.localLedger,P256L4677S1O0.packet,P256L4677S1O0.box),(P256L4677S2O0.localLedger,P256L4677S2O0.packet,P256L4677S2O0.box),(P256L4677S3O0.localLedger,P256L4677S3O0.packet,P256L4677S3O0.box),(P256L4677S4O0.localLedger,P256L4677S4O0.packet,P256L4677S4O0.box),(P256L4677S5O0.localLedger,P256L4677S5O0.packet,P256L4677S5O0.box),(P256L4677S6O0.localLedger,P256L4677S6O0.packet,P256L4677S6O0.box),(P256L4677S7O0.localLedger,P256L4677S7O0.packet,P256L4677S7O0.box),(P256L4684S0O0.localLedger,P256L4684S0O0.packet,P256L4684S0O0.box),(P256L4684S2O0.localLedger,P256L4684S2O0.packet,P256L4684S2O0.box),(P256L4684S3O0.localLedger,P256L4684S3O0.packet,P256L4684S3O0.box),(P256L4684S4O0.localLedger,P256L4684S4O0.packet,P256L4684S4O0.box),(P256L4684S5O0.localLedger,P256L4684S5O0.packet,P256L4684S5O0.box),(P256L4684S6O0.localLedger,P256L4684S6O0.packet,P256L4684S6O0.box)]
private theorem batchOK_Part0256Block0002 : CropRoute.batchPackets batchRows_Part0256Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L4671S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4671S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4671S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4671S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S1O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S2O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S4O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S5O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S6O0
namespace FifthStrict.CloudRoute.Crop.P256L4677S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4677S7O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S0O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S2O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S3O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S4O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S5O0
namespace FifthStrict.CloudRoute.Crop.P256L4684S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L4684S6O0
