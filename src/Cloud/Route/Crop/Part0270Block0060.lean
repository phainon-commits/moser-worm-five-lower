import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L17918S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,1,4,7,0] [0],.corner [1,72057594037927936,5,9,8,1,4,12,0] [0],.land 270 17918 0 0],[0,1,2,-7,1644605776948707,-6,-20620479572317871]⟩
def localLedger : Ledger := fun key => if key = (270,17918,0,0) then some [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1614540466412322,2152720621883097),(-20620479572317871,-16318180760227671),(1644605776948707,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17918S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17918S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,1,4,7,0] [0],.corner [1,72057594037927936,5,9,8,1,4,12,0] [0],.land 270 17918 1 0],[0,1,2,-7,809518790428114,-6,-21192533282169934]⟩
def localLedger : Ledger := fun key => if key = (270,17918,1,0) then some [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-21192533282169934,-16318180760227671),(809518790428114,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17918S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,12,1,2,0] [0],.land 270 17947 0 0,.corner [1,72057594037927936,6,9,8,5,1,4,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,2554629058389043,2,-5,12081619370602332]⟩
def localLedger : Ledger := fun key => if key = (270,17947,0,0) then some [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,5,1,4,0] [0],.land 270 17947 1 0],[0,1,-7,2438555803608988,0,-5,15500763736917058]⟩
def localLedger : Ledger := fun key => if key = (270,17947,1,0) then some [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,12,2,0,3,1,1,8,1,0,0] [0],.land 270 17947 2 0,.corner [1,72057594037927936,4,9,8,1,4,0] [0]],[0,1,-7,1314770066575436,2,-5,11687584667396909]⟩
def localLedger : Ledger := fun key => if key = (270,17947,2,0) then some [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-21757574346970227,-10878787173485114),(1314770066575436,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 5 0,.corner [1,72057594037927936,5,9,8,5,1,4,0] [0]],[0,1,-5,13224806614830595]⟩
def localLedger : Ledger := fun key => if key = (270,17947,5,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,13224806614830595),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S5O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,12,2,0,3,1,1,8,1,0,0] [0],.land 270 17947 6 0,.corner [1,72057594037927936,6,9,8,5,10,1,4,2,1,5,1,1,5,1,0,0] [0]],[0,1,-7,709102209680620,2,-5,11687584667396909]⟩
def localLedger : Ledger := fun key => if key = (270,17947,6,0) then some [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S6O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 7 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,15422491895969299]⟩
def localLedger : Ledger := fun key => if key = (270,17947,7,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15422491895969299),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S7O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 8 0,.corner [1,72057594037927936,7,9,0,8,10,1,6,4,2,2,5,1,1,10,1,0,0] [0]],[0,1,-5,15422491895969299]⟩
def localLedger : Ledger := fun key => if key = (270,17947,8,0) then some [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15422491895969299),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S8O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 9 0,.corner [1,72057594037927936,5,9,8,5,1,4,0] [0]],[0,1,-5,12457698762525383]⟩
def localLedger : Ledger := fun key => if key = (270,17947,9,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S9O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,8,5,10,1,4,7,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,9,8,5,10,1,4,7,12,2,1,5,1,1,5,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,8,9,8,5,10,1,4,7,12,2,2,5,1,1,10,1,0,2,3,5,1,1,8,1,0,0] [2,6,0,5,0,0,0],.corner [1,72057594037927936,6,9,8,1,4,7,12,2,0,2,1,1,8,1,0,0] [2,0,0]],[0,1,0,0,2,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,3,-4,-5439393586742557,4,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S10O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 11 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,16532913831612576]⟩
def localLedger : Ledger := fun key => if key = (270,17947,11,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16532913831612576),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S11O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,7,0] [2,10,0,6,0,0,0],.corner [1,72057594037927936,6,9,2,10,1,4,7,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,7,0] [0],.corner [2,40559061054754304,5,9,10,1,4,7,0,31498532983173632,5,9,8,1,4,7,0] [2,10,0,0,0],.corner [1,72057594037927936,6,9,2,10,1,4,7,1,4,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,7,2,1,4,1,1,10,1,0,0] [0],.corner [2,40884644943052800,5,9,10,1,4,7,0,31172949094875136,5,9,8,1,4,7,0] [2,0,0],.corner [2,40949013871794176,5,9,10,1,4,7,0,31108580166133760,5,9,8,1,4,7,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,2,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,4,0,-1,11790396253380733,0,0,0,5,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,2,6,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,7,0,0,8,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S12O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 13 0,.corner [1,72057594037927936,6,9,8,5,1,4,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-5,12619138757935778]⟩
def localLedger : Ledger := fun key => if key = (270,17947,13,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12619138757935778),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S13O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,12,0] [0],.land 270 17947 14 0,.corner [1,72057594037927936,7,9,8,5,10,1,4,12,2,1,5,1,1,5,1,0,0] [0]],[0,1,-7,1297675122965878,2,-5,11081916089926152]⟩
def localLedger : Ledger := fun key => if key = (270,17947,14,0) then some [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S14O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 15 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,14816823318498542]⟩
def localLedger : Ledger := fun key => if key = (270,17947,15,0) then some [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S15O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0060 : List (Ledger × CropRoute.Packet × Box) := [(P270L17918S0O0.localLedger,P270L17918S0O0.packet,P270L17918S0O0.box),(P270L17918S1O0.localLedger,P270L17918S1O0.packet,P270L17918S1O0.box),(P270L17947S0O0.localLedger,P270L17947S0O0.packet,P270L17947S0O0.box),(P270L17947S1O0.localLedger,P270L17947S1O0.packet,P270L17947S1O0.box),(P270L17947S2O0.localLedger,P270L17947S2O0.packet,P270L17947S2O0.box),(P270L17947S5O0.localLedger,P270L17947S5O0.packet,P270L17947S5O0.box),(P270L17947S6O0.localLedger,P270L17947S6O0.packet,P270L17947S6O0.box),(P270L17947S7O0.localLedger,P270L17947S7O0.packet,P270L17947S7O0.box),(P270L17947S8O0.localLedger,P270L17947S8O0.packet,P270L17947S8O0.box),(P270L17947S9O0.localLedger,P270L17947S9O0.packet,P270L17947S9O0.box),(P270L17947S10O0.localLedger,P270L17947S10O0.packet,P270L17947S10O0.box),(P270L17947S11O0.localLedger,P270L17947S11O0.packet,P270L17947S11O0.box),(P270L17947S12O0.localLedger,P270L17947S12O0.packet,P270L17947S12O0.box),(P270L17947S13O0.localLedger,P270L17947S13O0.packet,P270L17947S13O0.box),(P270L17947S14O0.localLedger,P270L17947S14O0.packet,P270L17947S14O0.box),(P270L17947S15O0.localLedger,P270L17947S15O0.packet,P270L17947S15O0.box)]
private theorem batchOK_Part0270Block0060 : CropRoute.batchPackets batchRows_Part0270Block0060 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L17918S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17918S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17918S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17918S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S5O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S6O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S7O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S8O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S9O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S10O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S11O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S12O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S13O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S14O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0060 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0060 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S15O0
