import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P515L1227S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-2690900777353873,-2152720621883098),(-19037877553598949,-17678029156913310),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1227 1 0,.corner [1,72057594037927936,9,0,6,2,10,1,11,8,5,4,1,1,0] [0]],[0,1,-7,-2612933019452952]⟩
def localLedger : Ledger := fun key => if key = (515,1227,1,0) then some [(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-2690900777353873,-2152720621883098),(-19037877553598949,-17678029156913310),(-4305441243766195,-2612933019452952),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1227S1O0
namespace FifthStrict.CloudRoute.Crop.P515L1276S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-4843621399236970,-4305441243766195),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 515 1276 1 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,5,4,1,1,0] [0]],[0,1,-7,-4405813148805385]⟩
def localLedger : Ledger := fun key => if key = (515,1276,1,0) then some [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-4843621399236970,-4305441243766195),(-14958332363542032,-13598483966856393),(-6458161865649292,-4405813148805385),(-2719696793371279,-1359848396685640),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1276S1O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(339121272237863355,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4574531321501583,-4305441243766195),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,6,2,7,1,11,4,12,0,2,1,5,1,1,2,1,0,2,2,5,1,1,0,1,0,0] [0],.land 515 1299 0 0],[0,1,-7,-6173839172822257]⟩
def localLedger : Ledger := fun key => if key = (515,1299,0,0) then some [(56593902016227524,61310060517579817),(339121272237863355,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4574531321501583,-4305441243766195),(-14958332363542032,-13598483966856393),(-6173839172822257,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1299S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,1,3,0] [0],.land 515 1299 2 0],[0,1,-7,-6315288950494650]⟩
def localLedger : Ledger := fun key => if key = (515,1299,2,0) then some [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6315288950494650,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1299S2O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,1,11,4,1,3,0] [0],.land 515 1299 4 0],[0,1,-7,-6315248598241989]⟩
def localLedger : Ledger := fun key => if key = (515,1299,4,0) then some [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6315248598241989,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1299S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(333815593923842024,334257733783343802),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-1076360310941549,-538180155470775),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1353 0 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,0] [0]],[0,1,-7,-107442916742133]⟩
def localLedger : Ledger := fun key => if key = (515,1353,0,0) then some [(56593902016227524,61310060517579817),(333815593923842024,334257733783343802),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-1076360310941549,-538180155470775),(-14958332363542032,-13598483966856393),(-2152720621883098,-107442916742133),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1353S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-538180155470775,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,1,11,4,1,1,0] [0],.land 515 1355 5 0],[0,1,-7,-3631768311922143]⟩
def localLedger : Ledger := fun key => if key = (515,1355,5,0) then some [(56593902016227524,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-538180155470775,0),(-12238635570170754,-10878787173485114),(-3631768311922143,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1355S5O0
namespace FifthStrict.CloudRoute.Crop.P515L1369S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1369 4 0,.corner [4,16677765460513536,6,5,0,6,2,7,1,0,11654775775623680,5,0,6,2,1,4,0,22452679350074880,5,0,2,1,8,4,0,21272373451715840,6,4,0,6,2,7,1,0] [4,0,6,0,1,0,5,0,0]],[0,1,-5,-822029429904979]⟩
def localLedger : Ledger := fun key => if key = (515,1369,4,0) then some [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-2152720621883098,-822029429904979),(-12238635570170754,-10878787173485114),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1369S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1458S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1458 4 0,.corner [1,72057594037927936,7,0,6,2,1,8,5,12,1,3,0] [0]],[0,1,-7,-81830044941351]⟩
def localLedger : Ledger := fun key => if key = (515,1458,4,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-81830044941351),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1458S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1467S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 515 1467 0 0,.corner [1,72057594037927936,8,0,6,2,1,8,5,4,12,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-2448971728827170]⟩
def localLedger : Ledger := fun key => if key = (515,1467,0,0) then some [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3229080932824647,-2448971728827170),(-4079545190056918,-3399620991714099),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1467S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,1,3,0] [0],.land 515 1488 2 0],[0,1,-7,-8099806796058981]⟩
def localLedger : Ledger := fun key => if key = (515,1488,2,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8099806796058981,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S2O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1488 3 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-295776247399363]⟩
def localLedger : Ledger := fun key => if key = (515,1488,3,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S3O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1488 5 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-295776247399363]⟩
def localLedger : Ledger := fun key => if key = (515,1488,5,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S5O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1488 7 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-509722449857375]⟩
def localLedger : Ledger := fun key => if key = (515,1488,7,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-509722449857375),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S7O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1488 9 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-295776247399363]⟩
def localLedger : Ledger := fun key => if key = (515,1488,9,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-295776247399363),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S9O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1488 11 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-509722449857375]⟩
def localLedger : Ledger := fun key => if key = (515,1488,11,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-509722449857375),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P515L1488S11O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0515Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P515L1227S1O0.localLedger,P515L1227S1O0.packet,P515L1227S1O0.box),(P515L1276S1O0.localLedger,P515L1276S1O0.packet,P515L1276S1O0.box),(P515L1299S0O0.localLedger,P515L1299S0O0.packet,P515L1299S0O0.box),(P515L1299S2O0.localLedger,P515L1299S2O0.packet,P515L1299S2O0.box),(P515L1299S4O0.localLedger,P515L1299S4O0.packet,P515L1299S4O0.box),(P515L1353S0O0.localLedger,P515L1353S0O0.packet,P515L1353S0O0.box),(P515L1355S5O0.localLedger,P515L1355S5O0.packet,P515L1355S5O0.box),(P515L1369S4O0.localLedger,P515L1369S4O0.packet,P515L1369S4O0.box),(P515L1458S4O0.localLedger,P515L1458S4O0.packet,P515L1458S4O0.box),(P515L1467S0O0.localLedger,P515L1467S0O0.packet,P515L1467S0O0.box),(P515L1488S2O0.localLedger,P515L1488S2O0.packet,P515L1488S2O0.box),(P515L1488S3O0.localLedger,P515L1488S3O0.packet,P515L1488S3O0.box),(P515L1488S5O0.localLedger,P515L1488S5O0.packet,P515L1488S5O0.box),(P515L1488S7O0.localLedger,P515L1488S7O0.packet,P515L1488S7O0.box),(P515L1488S9O0.localLedger,P515L1488S9O0.packet,P515L1488S9O0.box),(P515L1488S11O0.localLedger,P515L1488S11O0.packet,P515L1488S11O0.box)]
private theorem batchOK_Part0515Block0005 : CropRoute.batchPackets batchRows_Part0515Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P515L1227S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1227S1O0
namespace FifthStrict.CloudRoute.Crop.P515L1276S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1276S1O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1299S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1299S2O0
namespace FifthStrict.CloudRoute.Crop.P515L1299S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1299S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1353S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1355S5O0
namespace FifthStrict.CloudRoute.Crop.P515L1369S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1369S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1458S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1458S4O0
namespace FifthStrict.CloudRoute.Crop.P515L1467S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1467S0O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S2O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S3O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S5O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S7O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S9O0
namespace FifthStrict.CloudRoute.Crop.P515L1488S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0515Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0515Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P515L1488S11O0
