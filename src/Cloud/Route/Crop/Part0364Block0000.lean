import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P364L189S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,1,0] [0],.land 364 189 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,0] [0]],[0,1,2,-9,-1069031333051951,3,-7,5956339810402235,-7,4812519179922377]⟩
def localLedger : Ledger := fun key => if key = (364,189,0,0) then some [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4812519179922377,5956339810402235),(-1359848396685640,0),(-1069031333051951,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L189S0O0
namespace FifthStrict.CloudRoute.Crop.P364L189S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,5,10,1,6,4,7,2,0,5,1,1,9,1,2,2,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,4,7,12,1,2,0] [10,0,6,0,0],.corner [1,72057594037927936,9,0,9,8,2,10,3,1,4,7,2,2,7,1,1,2,1,2,2,5,1,1,3,1,0,0,0] [0],.corner [1,72057594037927936,10,0,9,2,5,10,3,1,6,4,7,2,1,6,1,1,2,1,2,1,5,1,1,5,1,0,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,3,-6,4079545190056917,-3,5305678314021330,-2,125567720098504814]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P364L189S1O0
namespace FifthStrict.CloudRoute.Crop.P364L189S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,1,0] [0],.land 364 189 2 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,0] [0]],[0,1,2,-9,-1102788154130899,3,-7,5976936032506096,-7,4805547607699208]⟩
def localLedger : Ledger := fun key => if key = (364,189,2,0) then some [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4805547607699208,5976936032506096),(-1359848396685640,0),(-1102788154130899,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L189S2O0
namespace FifthStrict.CloudRoute.Crop.P364L189S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,5,10,1,6,4,7,2,0,5,1,1,9,1,2,2,5,1,1,5,1,0,0,0] [0],.corner [2,39005759445378048,8,2,10,1,4,7,12,0,9,0,33051834592549888,8,9,2,10,1,6,4,12,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,3,1,4,7,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,10,0,9,2,5,10,3,1,6,4,7,2,1,6,1,1,2,1,2,1,5,1,1,5,1,0,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,3,-6,4079545190056917,-3,5305678314021330,-2,125567720098504814]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P364L189S3O0
namespace FifthStrict.CloudRoute.Crop.P364L189S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,2,0] [0],.land 364 189 4 0],[0,1,-9,-2083579198675885]⟩
def localLedger : Ledger := fun key => if key = (364,189,4,0) then some [(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(-2083579198675885,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L189S4O0
namespace FifthStrict.CloudRoute.Crop.P364L190S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,2,10,1,4,7,1,6,0] [0],.corner [1,72057594037927936,8,0,9,8,5,10,1,4,7,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,9,8,2,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 364 190 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,0] [0]],[0,1,2,3,-9,-1058405720235119,4,-7,5981688951408837,-7,4658805199744729,-6,2849737331891675]⟩
def localLedger : Ledger := fun key => if key = (364,190,0,0) then some [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2849737331891675,5439393586742556),(4658805199744729,5981688951408837),(-1359848396685640,0),(-1058405720235119,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L190S0O0
namespace FifthStrict.CloudRoute.Crop.P364L190S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,4,7,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,9,8,2,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 364 190 1 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,0] [0]],[0,1,2,-9,-1090306337691650,3,-7,5998253551126276,-7,4642729150514867]⟩
def localLedger : Ledger := fun key => if key = (364,190,1,0) then some [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4642729150514867,5998253551126276),(-1359848396685640,0),(-1090306337691650,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L190S1O0
namespace FifthStrict.CloudRoute.Crop.P364L206S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 364 206 0 0,.corner [1,72057594037927936,8,0,9,2,3,1,6,4,7,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,7909283635118938]⟩
def localLedger : Ledger := fun key => if key = (364,206,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,7909283635118938),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L206S0O0
namespace FifthStrict.CloudRoute.Crop.P364L206S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,3,1,11,4,0] [0],.land 364 206 3 0],[0,1,-7,1847468800867746]⟩
def localLedger : Ledger := fun key => if key = (364,206,3,0) then some [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1847468800867746,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L206S3O0
namespace FifthStrict.CloudRoute.Crop.P364L206S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,10581275665361664,6,0,9,5,1,11,4,0,47271332118972160,5,2,3,1,4,0,0,14204986253594112,5,0,9,5,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P364L206S4O0
namespace FifthStrict.CloudRoute.Crop.P364L206S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,3,1,4,2,2,5,1,1,5,1,0,0] [0],.land 364 206 5 0],[0,1,-7,1174495548261802]⟩
def localLedger : Ledger := fun key => if key = (364,206,5,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174495548261802,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L206S5O0
namespace FifthStrict.CloudRoute.Crop.P364L860S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.land 364 860 0 0,.corner [1,72057594037927936,7,0,9,3,1,6,4,7,0] [0]],[0,1,-7,11877083889925673]⟩
def localLedger : Ledger := fun key => if key = (364,860,0,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,11877083889925673),(-5439393586742557,-4079545190056918),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L860S0O0
namespace FifthStrict.CloudRoute.Crop.P364L860S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,6,4,7,2,0,4,1,1,9,1,0,0] [0],.land 364 860 1 0],[0,1,-5,5469490602620318]⟩
def localLedger : Ledger := fun key => if key = (364,860,1,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(5469490602620318,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L860S1O0
namespace FifthStrict.CloudRoute.Crop.P364L860S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,6,4,7,1,4,0] [0],.land 364 860 3 0],[0,1,-5,4990492069708834]⟩
def localLedger : Ledger := fun key => if key = (364,860,3,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4990492069708834,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L860S3O0
namespace FifthStrict.CloudRoute.Crop.P364L863S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,0] [0],.land 364 863 0 0],[0,1,-7,5977220660002545]⟩
def localLedger : Ledger := fun key => if key = (364,863,0,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5977220660002545,8610882487532388),(-5439393586742557,-2719696793371279),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L863S0O0
namespace FifthStrict.CloudRoute.Crop.P364L863S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,6,4,0] [0],.land 364 863 1 0],[0,1,-7,4341929768235120]⟩
def localLedger : Ledger := fun key => if key = (364,863,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4341929768235120,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P364L863S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0364Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P364L189S0O0.localLedger,P364L189S0O0.packet,P364L189S0O0.box),(P364L189S1O0.localLedger,P364L189S1O0.packet,P364L189S1O0.box),(P364L189S2O0.localLedger,P364L189S2O0.packet,P364L189S2O0.box),(P364L189S3O0.localLedger,P364L189S3O0.packet,P364L189S3O0.box),(P364L189S4O0.localLedger,P364L189S4O0.packet,P364L189S4O0.box),(P364L190S0O0.localLedger,P364L190S0O0.packet,P364L190S0O0.box),(P364L190S1O0.localLedger,P364L190S1O0.packet,P364L190S1O0.box),(P364L206S0O0.localLedger,P364L206S0O0.packet,P364L206S0O0.box),(P364L206S3O0.localLedger,P364L206S3O0.packet,P364L206S3O0.box),(P364L206S4O0.localLedger,P364L206S4O0.packet,P364L206S4O0.box),(P364L206S5O0.localLedger,P364L206S5O0.packet,P364L206S5O0.box),(P364L860S0O0.localLedger,P364L860S0O0.packet,P364L860S0O0.box),(P364L860S1O0.localLedger,P364L860S1O0.packet,P364L860S1O0.box),(P364L860S3O0.localLedger,P364L860S3O0.packet,P364L860S3O0.box),(P364L863S0O0.localLedger,P364L863S0O0.packet,P364L863S0O0.box),(P364L863S1O0.localLedger,P364L863S1O0.packet,P364L863S1O0.box)]
private theorem batchOK_Part0364Block0000 : CropRoute.batchPackets batchRows_Part0364Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P364L189S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L189S0O0
namespace FifthStrict.CloudRoute.Crop.P364L189S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L189S1O0
namespace FifthStrict.CloudRoute.Crop.P364L189S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L189S2O0
namespace FifthStrict.CloudRoute.Crop.P364L189S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L189S3O0
namespace FifthStrict.CloudRoute.Crop.P364L189S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L189S4O0
namespace FifthStrict.CloudRoute.Crop.P364L190S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L190S0O0
namespace FifthStrict.CloudRoute.Crop.P364L190S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L190S1O0
namespace FifthStrict.CloudRoute.Crop.P364L206S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L206S0O0
namespace FifthStrict.CloudRoute.Crop.P364L206S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L206S3O0
namespace FifthStrict.CloudRoute.Crop.P364L206S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L206S4O0
namespace FifthStrict.CloudRoute.Crop.P364L206S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L206S5O0
namespace FifthStrict.CloudRoute.Crop.P364L860S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L860S0O0
namespace FifthStrict.CloudRoute.Crop.P364L860S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L860S1O0
namespace FifthStrict.CloudRoute.Crop.P364L860S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L860S3O0
namespace FifthStrict.CloudRoute.Crop.P364L863S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L863S0O0
namespace FifthStrict.CloudRoute.Crop.P364L863S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0364Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0364Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P364L863S1O0
