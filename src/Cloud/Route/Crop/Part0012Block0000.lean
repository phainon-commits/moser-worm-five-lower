import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P12L334S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,1,4,8,0,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,8,0] [10,0,12,9,0,0,0],.corner [1,72057594037927936,8,9,6,1,7,4,8,0,12,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,8,0] [0],.corner [1,72057594037927936,7,9,1,7,4,8,0,12,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,8,0] [10,0,5,0,12,9,0,6,0,0,0],.corner [1,72057594037927936,4,9,1,4,8,0] [10,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,5,6,1,4,8,1,4,0] [0],.corner [1,72057594037927936,5,9,1,7,4,8,0] [6,10,0,12,9,0,8,0,0,0,0]],[0,1,2,-6,-20397725950284588,3,2,-6,-20397725950284588,-4,-20397725950284588,3,4,-6,-20397725950284588,3,4,-6,-20397725950284588,-4,-20397725950284588,-2,8842797190035550,3,2,-6,-20397725950284588,5,-4,-20397725950284588,3,4,-6,-20397725950284588,6,-4,-20397725950284588,-2,8842797190035550,-5,269090077735387,7,-1,17096074567402063,-7,2152720621883097,8,9,7,-1,17096074567402063,-7,2152720621883097,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L334S0O0
namespace FifthStrict.CloudRoute.Crop.P12L334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,1,4,8,0,12,2,1,4,1,1,1,1,0,0] [6,0,0],.corner [2,15959129738736640,5,9,6,1,4,8,0,56098464299191296,4,9,1,4,8,0] [0],.corner [1,72057594037927936,8,9,5,6,1,4,8,0,12,2,0,4,1,1,5,1,0,0] [6,0,2,1,9,0,10,0,4,0,5,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,2,3,-1,17685594380071100,-6,-19037877553598949,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L334S1O0
namespace FifthStrict.CloudRoute.Crop.P12L367S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,1,11,4,8,0,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.land 12 367 0 0],[0,1,2,-9,-6329175169441699,-7,2449952432682026]⟩
def localLedger : Ledger := fun key => if key = (12,367,0,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(2449952432682026,4305441243766194),(-8159090380113836,-5439393586742557),(-6329175169441699,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L367S0O0
namespace FifthStrict.CloudRoute.Crop.P12L367S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,11,4,8,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,6,1,11,4,8,0,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.land 12 367 1 0,.corner [1,72057594037927936,7,9,6,1,11,4,8,0,2,0,4,1,1,6,1,0,0] [6,0,12,10,8,0,0,0,0]],[0,1,2,3,-9,-5491841427139003,-7,2815040159210532,-6,-21556623731596955,4,-4,-19881955526415623]⟩
def localLedger : Ledger := fun key => if key = (12,367,1,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19881955526415623),(0,538180155470774),(-21556623731596955,-19037877553598949),(2815040159210532,4305441243766194),(-8159090380113836,-5439393586742557),(-5491841427139003,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L367S1O0
namespace FifthStrict.CloudRoute.Crop.P12L367S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,5,6,1,11,4,8,0,2,1,5,1,1,6,1,0,0] [0],.land 12 367 2 0],[0,1,-7,592982838040379]⟩
def localLedger : Ledger := fun key => if key = (12,367,2,0) then some [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(592982838040379,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L367S2O0
namespace FifthStrict.CloudRoute.Crop.P12L367S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,6,1,4,8,0,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,8,0,1,3,0] [0],.land 12 367 3 0,.corner [1,72057594037927936,6,9,6,1,4,8,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-9,-5826757918467889,-7,1313349811396949,3,-5,1488615497375402]⟩
def localLedger : Ledger := fun key => if key = (12,367,3,0) then some [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,1488615497375402),(-21757574346970227,-16318180760227671),(1313349811396949,4305441243766194),(-8159090380113836,-5439393586742557),(-5826757918467889,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L367S3O0
namespace FifthStrict.CloudRoute.Crop.P12L367S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(14148475504056880,21222713256085320),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,33505303557362176,4,0,2,1,4,0,32595329292864512,5,9,1,4,8,0,0,5956961187701248,5,9,5,1,4,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L367S4O0
namespace FifthStrict.CloudRoute.Crop.P12L380S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,9,5,6,1,11,4,2,0,4,1,1,2,1,0,0] [0],.land 12 380 0 0,.corner [1,72057594037927936,7,0,2,9,10,1,7,8,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,7274080091003915,-7,430774708677540]⟩
def localLedger : Ledger := fun key => if key = (12,380,0,0) then some [(4716158501352293,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L380S0O0
namespace FifthStrict.CloudRoute.Crop.P12L380S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 12 380 1 0,.corner [1,72057594037927936,7,2,9,1,7,4,8,0,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,6991568926090994]⟩
def localLedger : Ledger := fun key => if key = (12,380,1,0) then some [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,6991568926090994),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P12L380S1O0
namespace FifthStrict.CloudRoute.Crop.P12L535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,4,8,0] [0],.corner [1,72057594037927936,6,9,6,1,4,8,12,2,1,4,1,1,1,1,0,0] [0],.land 12 535 1 0,.corner [2,52657456101722624,6,4,8,12,9,10,1,0,19400137936205312,5,9,1,4,8,12,0] [0]],[0,1,2,-7,5066625241265547,-6,-21229655192890454,3,-4,-16887360092653560]⟩
def localLedger : Ledger := fun key => if key = (12,535,1,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16887360092653560),(4843621399236968,5381801554707742),(-21229655192890454,-16318180760227671),(5066625241265547,8610882487532388),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P12L535S1O0
namespace FifthStrict.CloudRoute.Crop.P12L535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,4,8,0] [10,0,1,12,0,0,0],.corner [1,72057594037927936,6,9,6,1,4,8,12,2,1,4,1,1,1,1,0,0] [0],.land 12 535 2 0,.corner [1,72057594037927936,6,9,10,1,7,4,8,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,4,8,0] [0]],[0,1,2,3,-7,8313764527732039,-7,4725549266798300,-6,-21249781599481187,4,-4,-16865760828840691]⟩
def localLedger : Ledger := fun key => if key = (12,535,2,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16865760828840691),(4305441243766194,4843621399236968),(-21249781599481187,-16318180760227671),(4725549266798300,8313764527732039),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P12L535S2O0
namespace FifthStrict.CloudRoute.Crop.P12L535S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,4,8,0,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,8,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,4,8,1,4,0] [5,0,0]],[0,1,-3,17685594380071100,2,1,-3,17685594380071100,-2,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L535S4O0
namespace FifthStrict.CloudRoute.Crop.P12L535S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,4,8,1,4,0] [0],.corner [1,72057594037927936,5,9,1,4,8,0,0] [0],.corner [1,72057594037927936,4,9,1,4,8,0] [5,0,2,10,0,1,9,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,-3,17685594380071100,0,2,3,-1,17685594380071100,-3,17685594380071100,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L535S5O0
namespace FifthStrict.CloudRoute.Crop.P12L535S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(14148475504056880,21222713256085320),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,37017198035378688,4,0,2,1,4,0,25632837892454144,5,9,10,1,4,8,0,9407558110095104,5,9,5,1,4,8,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P12L535S11O0
namespace FifthStrict.CloudRoute.Crop.P12L633S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,5,6,1,11,4,8,0,2,2,6,1,1,1,1,0,0] [0],.land 12 633 0 0],[0,1,-7,5132351134515363]⟩
def localLedger : Ledger := fun key => if key = (12,633,0,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(5132351134515363,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P12L633S0O0
namespace FifthStrict.CloudRoute.Crop.P12L633S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,5,6,1,11,4,8,0,2,2,6,1,1,1,1,0,0] [0],.land 12 633 1 0],[0,1,-7,4772308160145452]⟩
def localLedger : Ledger := fun key => if key = (12,633,1,0) then some [(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(4772308160145452,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P12L633S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0012Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P12L334S0O0.localLedger,P12L334S0O0.packet,P12L334S0O0.box),(P12L334S1O0.localLedger,P12L334S1O0.packet,P12L334S1O0.box),(P12L367S0O0.localLedger,P12L367S0O0.packet,P12L367S0O0.box),(P12L367S1O0.localLedger,P12L367S1O0.packet,P12L367S1O0.box),(P12L367S2O0.localLedger,P12L367S2O0.packet,P12L367S2O0.box),(P12L367S3O0.localLedger,P12L367S3O0.packet,P12L367S3O0.box),(P12L367S4O0.localLedger,P12L367S4O0.packet,P12L367S4O0.box),(P12L380S0O0.localLedger,P12L380S0O0.packet,P12L380S0O0.box),(P12L380S1O0.localLedger,P12L380S1O0.packet,P12L380S1O0.box),(P12L535S1O0.localLedger,P12L535S1O0.packet,P12L535S1O0.box),(P12L535S2O0.localLedger,P12L535S2O0.packet,P12L535S2O0.box),(P12L535S4O0.localLedger,P12L535S4O0.packet,P12L535S4O0.box),(P12L535S5O0.localLedger,P12L535S5O0.packet,P12L535S5O0.box),(P12L535S11O0.localLedger,P12L535S11O0.packet,P12L535S11O0.box),(P12L633S0O0.localLedger,P12L633S0O0.packet,P12L633S0O0.box),(P12L633S1O0.localLedger,P12L633S1O0.packet,P12L633S1O0.box)]
private theorem batchOK_Part0012Block0000 : CropRoute.batchPackets batchRows_Part0012Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P12L334S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L334S0O0
namespace FifthStrict.CloudRoute.Crop.P12L334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L334S1O0
namespace FifthStrict.CloudRoute.Crop.P12L367S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L367S0O0
namespace FifthStrict.CloudRoute.Crop.P12L367S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L367S1O0
namespace FifthStrict.CloudRoute.Crop.P12L367S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L367S2O0
namespace FifthStrict.CloudRoute.Crop.P12L367S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L367S3O0
namespace FifthStrict.CloudRoute.Crop.P12L367S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L367S4O0
namespace FifthStrict.CloudRoute.Crop.P12L380S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L380S0O0
namespace FifthStrict.CloudRoute.Crop.P12L380S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L380S1O0
namespace FifthStrict.CloudRoute.Crop.P12L535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L535S1O0
namespace FifthStrict.CloudRoute.Crop.P12L535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L535S2O0
namespace FifthStrict.CloudRoute.Crop.P12L535S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L535S4O0
namespace FifthStrict.CloudRoute.Crop.P12L535S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L535S5O0
namespace FifthStrict.CloudRoute.Crop.P12L535S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L535S11O0
namespace FifthStrict.CloudRoute.Crop.P12L633S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L633S0O0
namespace FifthStrict.CloudRoute.Crop.P12L633S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0012Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0012Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P12L633S1O0
