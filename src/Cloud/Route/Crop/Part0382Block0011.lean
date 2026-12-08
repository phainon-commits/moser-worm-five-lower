import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L5043S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 5043 2 0,.corner [3,1088392170978304,5,0,9,1,11,4,0,40107851255264512,4,0,1,11,4,0,30861350611685120,5,0,10,1,11,4,0] [0]],[0,1,-5,13936822833614109]⟩
def localLedger : Ledger := fun key => if key = (382,5043,2,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13936822833614109),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5043S2O0
namespace FifthStrict.CloudRoute.Crop.P382L5059S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13185413809033969),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,1,3,11,4,7,1,6,0] [0],.land 382 5059 0 0,.corner [1,72057594037927936,7,0,9,1,3,11,4,7,2,1,5,1,1,1,1,0,0] [0]],[0,1,2,-7,14515702559349385,-6,8490526849938658]⟩
def localLedger : Ledger := fun key => if key = (382,5059,0,0) then some [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13185413809033969),(8490526849938658,10878787173485113),(12916323731298582,14515702559349385),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5059S0O0
namespace FifthStrict.CloudRoute.Crop.P382L5093S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,4,7,1,5,0] [0],.land 382 5093 9 0,.corner [1,72057594037927936,6,0,9,1,11,4,7,1,4,0] [0],.corner [1,72057594037927936,7,0,9,1,11,6,4,7,1,6,0] [0],.corner [4,24938438445518080,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,37206358216728832,6,9,1,11,4,12,0,2,0,3,1,1,1,1,0,0,4956398687840512,5,0,1,11,4,12,0,4956398687840512,5,0,9,1,3,4,0] [0]],[0,1,2,-8,2293855507869545,3,-7,14133554476856460,-6,3750804574969037,4,-5,13587361516928668,4,-4,12159915711132063]⟩
def localLedger : Ledger := fun key => if key = (382,5093,9,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12159915711132063),(12916323731298582,13587361516928668),(3750804574969037,5439393586742556),(12916323731298582,14133554476856460),(0,2293855507869545),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5093S9O0
namespace FifthStrict.CloudRoute.Crop.P382L5093S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 5093 10 0,.corner [1,72057594037927936,6,0,9,1,11,4,7,1,5,0] [0],.corner [4,24938438445518080,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,37206358216728832,6,9,1,11,4,12,0,2,0,3,1,1,1,1,0,0,4956398687840512,5,0,1,11,4,12,0,4956398687840512,5,0,9,1,3,4,0] [0]],[0,1,-7,15092754183923920,2,-4,13527466524188402]⟩
def localLedger : Ledger := fun key => if key = (382,5093,10,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5093S10O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.land 382 5521 0 0,.corner [1,72057594037927936,6,0,5,1,11,4,7,1,3,0] [0]],[0,1,-5,12093521843985516]⟩
def localLedger : Ledger := fun key => if key = (382,5521,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12093521843985516),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5521S0O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 5521 1 0,.corner [1,72057594037927936,4,0,1,11,4,0] [0]],[0,1,-5,12171315943084804]⟩
def localLedger : Ledger := fun key => if key = (382,5521,1,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5521S1O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 5521 2 0,.corner [1,72057594037927936,4,0,1,11,4,0] [0]],[0,1,-5,12171315943084804]⟩
def localLedger : Ledger := fun key => if key = (382,5521,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5521S2O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 5521 3 0,.corner [1,72057594037927936,4,0,1,11,4,0] [0]],[0,1,-5,12171315943084804]⟩
def localLedger : Ledger := fun key => if key = (382,5521,3,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5521S3O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 5521 4 0,.corner [1,72057594037927936,7,0,8,5,1,11,6,4,2,0,4,1,1,8,1,0,0] [0]],[0,1,-5,12171315943084804]⟩
def localLedger : Ledger := fun key => if key = (382,5521,4,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L5521S4O0
namespace FifthStrict.CloudRoute.Crop.P382L6416S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21077650148627406),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,1,3,6,4,12,1,6,0] [0],.land 382 6416 0 0,.corner [1,72057594037927936,8,0,2,1,3,6,4,7,12,1,3,0] [0],.corner [1,72057594037927936,7,0,8,1,3,6,4,12,1,4,0] [0],.corner [3,16530898155709184,6,5,3,6,4,7,0,2,2,5,1,1,4,1,0,0,27763347941109504,5,0,8,3,4,7,0,27763347941109248,6,0,2,1,3,6,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,0,-9,5773518165112966,-8,122280295930482,2,-7,12914076254940540,3,-6,16226214373533003,4,-5,11747507762598850]⟩
def localLedger : Ledger := fun key => if key = (382,6416,0,0) then some [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21077650148627406),(10763603109415485,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6416S0O0
namespace FifthStrict.CloudRoute.Crop.P382L6416S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 6416 1 0,.corner [1,72057594037927936,7,0,2,1,3,6,4,12,1,3,0] [0],.corner [3,16530898155709184,6,5,3,6,4,7,0,2,2,5,1,1,4,1,0,0,27763347941109504,5,0,8,3,4,7,0,27763347941109248,6,0,2,1,3,6,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,6433080778892510,2,-5,11739505046204998]⟩
def localLedger : Ledger := fun key => if key = (382,6416,1,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,11739505046204998),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6433080778892510)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6416S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6455S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,1,3,6,4,12,2,0,3,1,1,5,1,0,0] [0],.land 382 6455 1 0,.corner [1,72057594037927936,7,0,5,1,3,6,4,12,1,1,0] [0]],[0,1,-7,10851550844090657,2,-5,12646142341301491]⟩
def localLedger : Ledger := fun key => if key = (382,6455,1,0) then some [(4716158501352293,7074237752028440),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12646142341301491),(13598483966856391,16318180760227669),(10851550844090657,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6455S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)]
def packet : CropRoute.Packet := ⟨#[.land 382 6569 0 0,.corner [1,72057594037927936,5,0,1,11,4,12,0] [0]],[0,1,-5,11708039656616456]⟩
def localLedger : Ledger := fun key => if key = (382,6569,0,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11708039656616456),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6569S0O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)]
def packet : CropRoute.Packet := ⟨#[.land 382 6569 1 0,.corner [1,72057594037927936,5,0,1,11,4,12,0] [0]],[0,1,-5,11708039656616456]⟩
def localLedger : Ledger := fun key => if key = (382,6569,1,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11708039656616456),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6569S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 382 6569 2 0,.corner [1,72057594037927936,7,0,2,5,1,6,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,5,1,6,4,12,2,0,3,1,1,5,1,0,0] [0]],[0,1,-6,19469513710813213,2,-5,10467803083010090]⟩
def localLedger : Ledger := fun key => if key = (382,6569,2,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10467803083010090),(16318180760227669,19469513710813213),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6569S2O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 382 6569 3 0,.corner [1,72057594037927936,7,0,2,8,5,6,4,12,1,5,0] [0],.corner [1,72057594037927936,5,0,1,6,4,12,0] [0]],[0,1,-6,20526450176705898,2,-5,10722675837153824]⟩
def localLedger : Ledger := fun key => if key = (382,6569,3,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10722675837153824),(16318180760227669,20526450176705898),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L6569S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0011 : List (Ledger × CropRoute.Packet × Box) := [(P382L5043S2O0.localLedger,P382L5043S2O0.packet,P382L5043S2O0.box),(P382L5059S0O0.localLedger,P382L5059S0O0.packet,P382L5059S0O0.box),(P382L5093S9O0.localLedger,P382L5093S9O0.packet,P382L5093S9O0.box),(P382L5093S10O0.localLedger,P382L5093S10O0.packet,P382L5093S10O0.box),(P382L5521S0O0.localLedger,P382L5521S0O0.packet,P382L5521S0O0.box),(P382L5521S1O0.localLedger,P382L5521S1O0.packet,P382L5521S1O0.box),(P382L5521S2O0.localLedger,P382L5521S2O0.packet,P382L5521S2O0.box),(P382L5521S3O0.localLedger,P382L5521S3O0.packet,P382L5521S3O0.box),(P382L5521S4O0.localLedger,P382L5521S4O0.packet,P382L5521S4O0.box),(P382L6416S0O0.localLedger,P382L6416S0O0.packet,P382L6416S0O0.box),(P382L6416S1O0.localLedger,P382L6416S1O0.packet,P382L6416S1O0.box),(P382L6455S1O0.localLedger,P382L6455S1O0.packet,P382L6455S1O0.box),(P382L6569S0O0.localLedger,P382L6569S0O0.packet,P382L6569S0O0.box),(P382L6569S1O0.localLedger,P382L6569S1O0.packet,P382L6569S1O0.box),(P382L6569S2O0.localLedger,P382L6569S2O0.packet,P382L6569S2O0.box),(P382L6569S3O0.localLedger,P382L6569S3O0.packet,P382L6569S3O0.box)]
private theorem batchOK_Part0382Block0011 : CropRoute.batchPackets batchRows_Part0382Block0011 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L5043S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5043S2O0
namespace FifthStrict.CloudRoute.Crop.P382L5059S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5059S0O0
namespace FifthStrict.CloudRoute.Crop.P382L5093S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5093S9O0
namespace FifthStrict.CloudRoute.Crop.P382L5093S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5093S10O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5521S0O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5521S1O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5521S2O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5521S3O0
namespace FifthStrict.CloudRoute.Crop.P382L5521S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L5521S4O0
namespace FifthStrict.CloudRoute.Crop.P382L6416S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6416S0O0
namespace FifthStrict.CloudRoute.Crop.P382L6416S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6416S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6455S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6455S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6569S0O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6569S1O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6569S2O0
namespace FifthStrict.CloudRoute.Crop.P382L6569S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0011 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0011 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L6569S3O0
