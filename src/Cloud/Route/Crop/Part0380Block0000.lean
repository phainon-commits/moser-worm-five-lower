import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P380L149S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,2,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 380 149 0 0],[0,1,-9,-1984928028982319]⟩
def localLedger : Ledger := fun key => if key = (380,149,0,0) then some [(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1984928028982319,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L149S0O0
namespace FifthStrict.CloudRoute.Crop.P380L149S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,2,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 380 149 1 0],[0,1,-9,-2151687315984594]⟩
def localLedger : Ledger := fun key => if key = (380,149,1,0) then some [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2151687315984594,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L149S1O0
namespace FifthStrict.CloudRoute.Crop.P380L149S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0],.land 380 149 2 0],[0,1,-9,-1897141703317792]⟩
def localLedger : Ledger := fun key => if key = (380,149,2,0) then some [(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1897141703317792,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L149S2O0
namespace FifthStrict.CloudRoute.Crop.P380L149S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,8,2,10,1,6,4,7,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.land 380 149 3 0],[0,1,-9,-2060525812615330]⟩
def localLedger : Ledger := fun key => if key = (380,149,3,0) then some [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2060525812615330,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L149S3O0
namespace FifthStrict.CloudRoute.Crop.P380L150S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,1,0] [0],.land 380 150 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0]],[0,1,2,-9,-1256398371373133,3,-7,6179226919128473,-7,4703695639678477]⟩
def localLedger : Ledger := fun key => if key = (380,150,0,0) then some [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703695639678477,6179226919128473),(0,2719696793371278),(-1256398371373133,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L150S0O0
namespace FifthStrict.CloudRoute.Crop.P380L150S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,6,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,1,0] [0],.land 380 150 1 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0]],[0,1,2,-9,-1258325191437707,3,-7,6192525868684113,-7,4703998281573437]⟩
def localLedger : Ledger := fun key => if key = (380,150,1,0) then some [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703998281573437,6192525868684113),(0,2719696793371278),(-1258325191437707,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L150S1O0
namespace FifthStrict.CloudRoute.Crop.P380L150S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0],.land 380 150 2 0],[0,1,-9,-1626256310626950]⟩
def localLedger : Ledger := fun key => if key = (380,150,2,0) then some [(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1626256310626950,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L150S2O0
namespace FifthStrict.CloudRoute.Crop.P380L150S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,8,2,5,10,1,4,7,2,2,7,1,1,2,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0],.land 380 150 3 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,7,0] [0]],[0,1,2,-9,-1666138027199122,3,-7,6434370609825789,-7,4893297183990775]⟩
def localLedger : Ledger := fun key => if key = (380,150,3,0) then some [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4893297183990775,6434370609825789),(0,2719696793371278),(-1666138027199122,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L150S3O0
namespace FifthStrict.CloudRoute.Crop.P380L150S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,1,4,7,2,2,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,3,0] [0],.land 380 150 4 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,5,0] [0]],[0,1,2,-9,-1624170243279552,3,-7,6436827773782482,-7,4892842500572396]⟩
def localLedger : Ledger := fun key => if key = (380,150,4,0) then some [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4892842500572396,6436827773782482),(0,2719696793371278),(-1624170243279552,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L150S4O0
namespace FifthStrict.CloudRoute.Crop.P380L155S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,6,4,1,3,0] [0],.land 380 155 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,5,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,6,4,1,5,0] [0]],[0,1,-9,-1704910777399050,2,-7,6385694984477228,3,-6,7690598204701052]⟩
def localLedger : Ledger := fun key => if key = (380,155,0,0) then some [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L155S0O0
namespace FifthStrict.CloudRoute.Crop.P380L166S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,6,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,8,10,1,6,4,1,3,0] [0],.land 380 166 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,5,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,1,7,0] [0]],[0,1,2,-9,-1919698612555425,3,-7,6403506180571523,-7,4595624380716333,4,-6,7547960197302973]⟩
def localLedger : Ledger := fun key => if key = (380,166,0,0) then some [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7547960197302973),(4595624380716333,6403506180571523),(0,2719696793371278),(-1919698612555425,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L166S0O0
namespace FifthStrict.CloudRoute.Crop.P380L166S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,6,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,8,10,1,6,4,1,3,0] [0],.land 380 166 1 0,.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,1,7,0] [0]],[0,1,2,-9,-2097387595421373,-7,4690223031321206,3,-6,7616340692317146]⟩
def localLedger : Ledger := fun key => if key = (380,166,1,0) then some [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7616340692317146),(4690223031321206,6458161865649291),(0,2719696793371278),(-2097387595421373,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L166S1O0
namespace FifthStrict.CloudRoute.Crop.P380L173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 380 173 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,7,0] [0]],[0,1,-7,8586637268866447]⟩
def localLedger : Ledger := fun key => if key = (380,173,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8586637268866447),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L173S0O0
namespace FifthStrict.CloudRoute.Crop.P380L173S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,3,1,11,4,0] [0],.land 380 173 2 0],[0,1,-7,901297827378283]⟩
def localLedger : Ledger := fun key => if key = (380,173,2,0) then some [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(901297827378283,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L173S2O0
namespace FifthStrict.CloudRoute.Crop.P380L173S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 380 173 3 0],[0,1,-7,1174495548261802]⟩
def localLedger : Ledger := fun key => if key = (380,173,3,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174495548261802,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L173S3O0
namespace FifthStrict.CloudRoute.Crop.P380L173S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,11,4,0] [0],.land 380 173 4 0],[0,1,-7,1174271449144344]⟩
def localLedger : Ledger := fun key => if key = (380,173,4,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174271449144344,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L173S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0380Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P380L149S0O0.localLedger,P380L149S0O0.packet,P380L149S0O0.box),(P380L149S1O0.localLedger,P380L149S1O0.packet,P380L149S1O0.box),(P380L149S2O0.localLedger,P380L149S2O0.packet,P380L149S2O0.box),(P380L149S3O0.localLedger,P380L149S3O0.packet,P380L149S3O0.box),(P380L150S0O0.localLedger,P380L150S0O0.packet,P380L150S0O0.box),(P380L150S1O0.localLedger,P380L150S1O0.packet,P380L150S1O0.box),(P380L150S2O0.localLedger,P380L150S2O0.packet,P380L150S2O0.box),(P380L150S3O0.localLedger,P380L150S3O0.packet,P380L150S3O0.box),(P380L150S4O0.localLedger,P380L150S4O0.packet,P380L150S4O0.box),(P380L155S0O0.localLedger,P380L155S0O0.packet,P380L155S0O0.box),(P380L166S0O0.localLedger,P380L166S0O0.packet,P380L166S0O0.box),(P380L166S1O0.localLedger,P380L166S1O0.packet,P380L166S1O0.box),(P380L173S0O0.localLedger,P380L173S0O0.packet,P380L173S0O0.box),(P380L173S2O0.localLedger,P380L173S2O0.packet,P380L173S2O0.box),(P380L173S3O0.localLedger,P380L173S3O0.packet,P380L173S3O0.box),(P380L173S4O0.localLedger,P380L173S4O0.packet,P380L173S4O0.box)]
private theorem batchOK_Part0380Block0000 : CropRoute.batchPackets batchRows_Part0380Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P380L149S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L149S0O0
namespace FifthStrict.CloudRoute.Crop.P380L149S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L149S1O0
namespace FifthStrict.CloudRoute.Crop.P380L149S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L149S2O0
namespace FifthStrict.CloudRoute.Crop.P380L149S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L149S3O0
namespace FifthStrict.CloudRoute.Crop.P380L150S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L150S0O0
namespace FifthStrict.CloudRoute.Crop.P380L150S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L150S1O0
namespace FifthStrict.CloudRoute.Crop.P380L150S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L150S2O0
namespace FifthStrict.CloudRoute.Crop.P380L150S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L150S3O0
namespace FifthStrict.CloudRoute.Crop.P380L150S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L150S4O0
namespace FifthStrict.CloudRoute.Crop.P380L155S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L155S0O0
namespace FifthStrict.CloudRoute.Crop.P380L166S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L166S0O0
namespace FifthStrict.CloudRoute.Crop.P380L166S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L166S1O0
namespace FifthStrict.CloudRoute.Crop.P380L173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L173S0O0
namespace FifthStrict.CloudRoute.Crop.P380L173S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L173S2O0
namespace FifthStrict.CloudRoute.Crop.P380L173S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L173S3O0
namespace FifthStrict.CloudRoute.Crop.P380L173S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L173S4O0
