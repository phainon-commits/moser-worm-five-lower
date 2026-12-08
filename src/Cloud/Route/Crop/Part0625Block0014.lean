import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L2085S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 2085 0 0],[0,1,-5,-7576200288982378]⟩
def localLedger : Ledger := fun key => if key = (625,2085,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-7576200288982378,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2085S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 2085 1 0],[0,1,-5,-8112121438880063]⟩
def localLedger : Ledger := fun key => if key = (625,2085,1,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8112121438880063,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2085S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 2085 2 0],[0,1,-5,-6906294528154629]⟩
def localLedger : Ledger := fun key => if key = (625,2085,2,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-6906294528154629,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2085S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 2085 3 0],[0,1,-5,-7642011930769098]⟩
def localLedger : Ledger := fun key => if key = (625,2085,3,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-7642011930769098,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2085S3O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,5,12,2,1,4,1,1,10,1,0,0] [0],.land 625 2085 8 0],[0,1,-5,-7539284462980807]⟩
def localLedger : Ledger := fun key => if key = (625,2085,8,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-7539284462980807,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2085S8O0
namespace FifthStrict.CloudRoute.Crop.P625L2093S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,7,2,1,11,4,5,12,1,3,0] [0],.land 625 2093 4 0],[0,1,-6,50440315826549]⟩
def localLedger : Ledger := fun key => if key = (625,2093,4,0) then some [(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(50440315826549,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2093S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2101S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,7,2,1,11,4,5,12,1,3,0] [0],.land 625 2101 4 0],[0,1,-6,477690687579695]⟩
def localLedger : Ledger := fun key => if key = (625,2101,4,0) then some [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(477690687579695,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2101S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2127S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 2127 0 0,.corner [1,72057594037927936,7,0,9,7,10,1,3,4,1,5,0] [0]],[0,1,-5,-34073874492714]⟩
def localLedger : Ledger := fun key => if key = (625,2127,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-34073874492714),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2127S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2127S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 2127 1 0,.corner [1,72057594037927936,6,0,7,10,1,3,4,0] [0]],[0,1,-5,-113072055988376]⟩
def localLedger : Ledger := fun key => if key = (625,2127,1,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-113072055988376),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2127S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2294S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(1768559438007110,3537118876014220),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,7,1,12,1,4,0] [0],.corner [1,72057594037927936,6,0,6,2,7,1,12,2,1,4,1,1,2,1,0,0] [0],.land 625 2294 0 0],[0,1,2,-7,-15355943104995571,-4,12645448426670905]⟩
def localLedger : Ledger := fun key => if key = (625,2294,0,0) then some [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(1768559438007110,3537118876014220),(12645448426670905,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-15355943104995571,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2294S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2294S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 2294 1 0,.corner [1,72057594037927936,5,0,2,1,5,12,0] [0]],[0,1,-7,-9611122597284150]⟩
def localLedger : Ledger := fun key => if key = (625,2294,1,0) then some [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-9611122597284150),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2294S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2334S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,10,1,12,0] [0],.land 625 2334 0 0],[0,1,-7,-16333877786512893]⟩
def localLedger : Ledger := fun key => if key = (625,2334,0,0) then some [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-16333877786512893,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2334S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2334S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 2334 2 0,.corner [1,72057594037927936,7,0,2,10,11,1,5,12,2,1,5,1,1,10,1,0,0] [0]],[0,1,-7,-8764009918894567]⟩
def localLedger : Ledger := fun key => if key = (625,2334,2,0) then some [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8764009918894567),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2334S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,8,1,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,12,0] [0],.corner [1,72057594037927936,7,0,6,2,7,8,1,12,2,0,4,1,1,6,1,0,0] [0],.land 625 2350 0 0,.corner [1,72057594037927936,7,0,2,7,8,1,5,12,0] [0]],[0,1,2,3,1,-9,-1086846132025947,4,-7,-14323366429343347,-7,-16073703034599848,0,-6,12883002858663564,-5,-11116348811237176,-4,14274504895402169]⟩
def localLedger : Ledger := fun key => if key = (625,2350,0,0) then some [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(14274504895402169,16318180760227669),(-11116348811237176,-10763603109415486),(10878787173485113,12883002858663564),(-16073703034599848,-14323366429343347),(2719696793371278,5439393586742556),(-2152720621883098,-1086846132025947)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2350S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,12,0] [0],.corner [1,72057594037927936,4,0,2,1,12,0] [0],.corner [1,72057594037927936,8,0,6,2,7,8,11,1,12,2,0,4,1,1,6,1,0,0] [0],.land 625 2350 1 0,.corner [1,72057594037927936,8,0,2,7,10,11,1,5,12,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,8,1,12,1,5,0] [0]],[0,1,2,3,1,-9,-1155490357834299,4,-7,-13357639745407931,-7,-14820942130573750,5,-6,12758560114336003,-5,-11737011132875345,-4,14509793116062334]⟩
def localLedger : Ledger := fun key => if key = (625,2350,1,0) then some [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(14509793116062334,16318180760227669),(-11737011132875345,-10763603109415486),(10878787173485113,12758560114336003),(-14820942130573750,-13357639745407931),(2719696793371278,5439393586742556),(-2152720621883098,-1155490357834299)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2350S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,11,1,5,12,2,1,5,1,1,7,1,0,0] [5,0,0],.corner [1,72057594037927936,4,0,2,1,12,0] [0],.land 625 2350 4 0,.corner [1,72057594037927936,8,0,2,7,10,11,1,5,12,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,1,5,12,0] [0]],[0,1,2,3,-7,-10548378605239240,4,-6,13344520219261447,-5,-11634742671961075,-4,14281314338038753]⟩
def localLedger : Ledger := fun key => if key = (625,2350,4,0) then some [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,3537118876014220),(14281314338038753,16318180760227669),(-11634742671961075,-10763603109415486),(10878787173485113,13344520219261447),(-12916323731298583,-10548378605239240),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2350S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0014 : List (Ledger × CropRoute.Packet × Box) := [(P625L2085S0O0.localLedger,P625L2085S0O0.packet,P625L2085S0O0.box),(P625L2085S1O0.localLedger,P625L2085S1O0.packet,P625L2085S1O0.box),(P625L2085S2O0.localLedger,P625L2085S2O0.packet,P625L2085S2O0.box),(P625L2085S3O0.localLedger,P625L2085S3O0.packet,P625L2085S3O0.box),(P625L2085S8O0.localLedger,P625L2085S8O0.packet,P625L2085S8O0.box),(P625L2093S4O0.localLedger,P625L2093S4O0.packet,P625L2093S4O0.box),(P625L2101S4O0.localLedger,P625L2101S4O0.packet,P625L2101S4O0.box),(P625L2127S0O0.localLedger,P625L2127S0O0.packet,P625L2127S0O0.box),(P625L2127S1O0.localLedger,P625L2127S1O0.packet,P625L2127S1O0.box),(P625L2294S0O0.localLedger,P625L2294S0O0.packet,P625L2294S0O0.box),(P625L2294S1O0.localLedger,P625L2294S1O0.packet,P625L2294S1O0.box),(P625L2334S0O0.localLedger,P625L2334S0O0.packet,P625L2334S0O0.box),(P625L2334S2O0.localLedger,P625L2334S2O0.packet,P625L2334S2O0.box),(P625L2350S0O0.localLedger,P625L2350S0O0.packet,P625L2350S0O0.box),(P625L2350S1O0.localLedger,P625L2350S1O0.packet,P625L2350S1O0.box),(P625L2350S4O0.localLedger,P625L2350S4O0.packet,P625L2350S4O0.box)]
private theorem batchOK_Part0625Block0014 : CropRoute.batchPackets batchRows_Part0625Block0014 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L2085S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2085S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2085S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2085S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2085S3O0
namespace FifthStrict.CloudRoute.Crop.P625L2085S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2085S8O0
namespace FifthStrict.CloudRoute.Crop.P625L2093S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2093S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2101S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2101S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2127S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2127S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2127S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2127S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2294S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2294S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2294S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2294S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2334S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2334S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2334S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2334S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2350S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2350S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2350S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0014 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0014 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2350S4O0
