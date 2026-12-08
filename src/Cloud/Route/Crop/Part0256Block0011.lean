import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L6459S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,34539948050842624,4,9,2,1,4,0,31303005256414976,6,8,1,6,12,0,9,2,0,3,1,1,1,1,0,0,6214640730670336,4,8,2,1,4,0] [0],.land 256 6459 4 0],[0,1,-7,-14282323144355285]⟩
def localLedger : Ledger := fun key => if key = (256,6459,4,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14282323144355285,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6459S4O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,8,1,6,12,0,9,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6459S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,34539948050842624,4,9,2,1,4,0,31303005256414976,6,8,1,6,12,0,9,2,0,3,1,1,1,1,0,0,6214640730670336,4,8,2,1,4,0] [0],.land 256 6459 6 0],[0,1,-7,-14223543603170726]⟩
def localLedger : Ledger := fun key => if key = (256,6459,6,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-14223543603170726,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6459S6O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,34539948050842624,4,9,2,1,4,0,31303005256414976,6,8,1,6,12,0,9,2,0,3,1,1,1,1,0,0,6214640730670336,4,8,2,1,4,0] [9,0,0],.land 256 6459 7 0],[0,1,-7,-14151073119118961]⟩
def localLedger : Ledger := fun key => if key = (256,6459,7,0) then some [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-14151073119118961,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6459S7O0
namespace FifthStrict.CloudRoute.Crop.P256L6505S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-20397725950284588,-19037877553598949),(-10225422953944712,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6505 0 0,.corner [1,72057594037927936,8,0,2,10,1,11,6,12,4,0] [0]],[0,1,-7,-11601324521574105]⟩
def localLedger : Ledger := fun key => if key = (256,6505,0,0) then some [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-20397725950284588,-19037877553598949),(-10225422953944712,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11601324521574105),(-4079545190056918,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6505S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6505S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6505 1 0,.corner [1,72057594037927936,7,0,2,10,1,6,12,4,0] [0]],[0,1,-7,-11297653644171946]⟩
def localLedger : Ledger := fun key => if key = (256,6505,1,0) then some [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11297653644171946),(-4079545190056918,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6505S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,8,1,4,0] [0],.land 256 6541 0 0],[0,0,1,-7,-13987168753992469,0,-6,-8926347751926675,-4,-15550997247448719]⟩
def localLedger : Ledger := fun key => if key = (256,6541,0,0) then some [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550997247448719,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926347751926675),(-13987168753992469,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,12,2,2,5,1,1,5,1,0,0] [6,0,0],.land 256 6541 1 0],[0,1,-7,-14544792210062497]⟩
def localLedger : Ledger := fun key => if key = (256,6541,1,0) then some [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544792210062497,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,4,12,2,2,4,1,1,5,1,0,2,1,5,1,1,12,1,0,0] [0],.land 256 6541 2 0],[0,1,-7,-16770193724171950]⟩
def localLedger : Ledger := fun key => if key = (256,6541,2,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770193724171950,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S2O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,8,1,4,0] [0],.land 256 6541 3 0,.corner [1,72057594037927936,5,0,2,8,1,4,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,4,12,2,2,4,1,1,8,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,-7,-14959495192965818,2,-6,-7256384907636020,3,-5,-9030269214048175]⟩
def localLedger : Ledger := fun key => if key = (256,6541,3,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S3O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6541 4 0,.corner [1,72057594037927936,5,0,2,1,6,4,0] [0]],[0,1,-7,-9599167521857317]⟩
def localLedger : Ledger := fun key => if key = (256,6541,4,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9599167521857317),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S4O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6541 5 0,.corner [1,72057594037927936,7,0,9,2,1,6,4,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-9320239060519962]⟩
def localLedger : Ledger := fun key => if key = (256,6541,5,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9320239060519962),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6541S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,2,2,4,1,1,5,1,0,0] [0],.land 256 6576 0 0],[0,1,-7,-11838942364249517]⟩
def localLedger : Ledger := fun key => if key = (256,6576,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11838942364249517,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6576S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,2,2,4,1,1,5,1,0,0] [0],.land 256 6576 1 0],[0,1,-7,-12247778417846270]⟩
def localLedger : Ledger := fun key => if key = (256,6576,1,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12247778417846270,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6576S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 256 6576 2 0,.corner [1,72057594037927936,8,0,9,8,2,10,1,6,4,2,2,6,1,1,2,1,0,0] [0]],[0,1,2,-7,-8894902538464463,-7,-12596382249162660]⟩
def localLedger : Ledger := fun key => if key = (256,6576,2,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12596382249162660,-8894902538464463),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6576S2O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6576 3 0,.corner [1,72057594037927936,8,0,9,8,2,10,1,6,4,2,2,6,1,1,2,1,0,0] [0]],[0,1,-7,-9232908138849755]⟩
def localLedger : Ledger := fun key => if key = (256,6576,3,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9232908138849755),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6576S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0011 : List (Ledger × CropRoute.Packet × Box) := [(P256L6459S4O0.localLedger,P256L6459S4O0.packet,P256L6459S4O0.box),(P256L6459S5O0.localLedger,P256L6459S5O0.packet,P256L6459S5O0.box),(P256L6459S6O0.localLedger,P256L6459S6O0.packet,P256L6459S6O0.box),(P256L6459S7O0.localLedger,P256L6459S7O0.packet,P256L6459S7O0.box),(P256L6505S0O0.localLedger,P256L6505S0O0.packet,P256L6505S0O0.box),(P256L6505S1O0.localLedger,P256L6505S1O0.packet,P256L6505S1O0.box),(P256L6541S0O0.localLedger,P256L6541S0O0.packet,P256L6541S0O0.box),(P256L6541S1O0.localLedger,P256L6541S1O0.packet,P256L6541S1O0.box),(P256L6541S2O0.localLedger,P256L6541S2O0.packet,P256L6541S2O0.box),(P256L6541S3O0.localLedger,P256L6541S3O0.packet,P256L6541S3O0.box),(P256L6541S4O0.localLedger,P256L6541S4O0.packet,P256L6541S4O0.box),(P256L6541S5O0.localLedger,P256L6541S5O0.packet,P256L6541S5O0.box),(P256L6576S0O0.localLedger,P256L6576S0O0.packet,P256L6576S0O0.box),(P256L6576S1O0.localLedger,P256L6576S1O0.packet,P256L6576S1O0.box),(P256L6576S2O0.localLedger,P256L6576S2O0.packet,P256L6576S2O0.box),(P256L6576S3O0.localLedger,P256L6576S3O0.packet,P256L6576S3O0.box)]
private theorem batchOK_Part0256Block0011 : CropRoute.batchPackets batchRows_Part0256Block0011 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L6459S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6459S4O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6459S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6459S6O0
namespace FifthStrict.CloudRoute.Crop.P256L6459S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6459S7O0
namespace FifthStrict.CloudRoute.Crop.P256L6505S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6505S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6505S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6505S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S2O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S3O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S4O0
namespace FifthStrict.CloudRoute.Crop.P256L6541S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6541S5O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6576S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6576S1O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6576S2O0
namespace FifthStrict.CloudRoute.Crop.P256L6576S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0011 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0011 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6576S3O0
