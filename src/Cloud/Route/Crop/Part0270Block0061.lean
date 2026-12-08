import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L17947S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 17947 16 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,14816823318498542]⟩
def localLedger : Ledger := fun key => if key = (270,17947,16,0) then some [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17947S16O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,7,1,5,0] [0],.corner [1,72057594037927936,7,9,8,10,1,6,4,7,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,7,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,7,1,5,0] [2,10,0,0,0],.corner [1,72057594037927936,6,9,8,10,1,4,7,2,1,4,1,1,10,1,0,0] [2,0,0],.corner [3,69248973702846464,7,12,9,2,10,1,11,4,0,1812158108371200,5,9,10,1,4,7,0,996462226710272,5,9,8,1,4,7,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,2,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,4,0,0,5,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,6,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,1,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,-2,148558992792597245]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S17O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,8,1,4,7,0] [2,0,0],.corner [3,69285332765072896,7,12,9,2,10,1,11,4,0,1788698771912192,5,9,10,1,4,7,0,983562500942848,5,9,8,1,4,7,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,7,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,8,10,1,4,6,7,2,2,6,1,1,1,1,0,0] [0],.corner [3,69316697648437248,7,12,9,2,10,1,11,4,0,1768461744145664,5,9,10,1,4,7,0,972434645345024,5,9,8,1,4,7,0] [0],.corner [1,72057594037927936,5,9,8,1,6,7,0] [0]],[0,1,0,-1,11790396253380733,0,0,0,2,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,4,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,0,1,0,0,0,5,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,6,-4,-5439393586742557,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S18O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,9,8,10,1,6,4,7,12,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,8,10,1,6,4,12,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,9,0,8,10,1,6,4,7,12,2,2,7,1,1,10,1,2,2,5,1,1,6,1,0,0,0] [0],.corner [1,72057594037927936,8,9,8,10,1,6,4,7,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,8,10,1,4,7,12,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,8,10,1,6,4,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,3,-4,-5439393586742557,0,1,0,-1,11790396253380733,2,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,0,0,0,0,4,5,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,6,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,-2,148558992792597245]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S19O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,10,1,6,4,12,2,3,6,1,1,6,1,0,0] [5,2,12,0,1,0,0,0,0],.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [3,69504513529191680,7,12,9,2,10,1,11,4,0,1734594146605312,6,10,1,4,7,12,9,0,818486362130944,6,4,12,9,8,10,1,0] [0],.corner [1,72057594037927936,7,9,8,10,1,4,7,12,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,8,1,6,12,0] [0]],[0,1,1,1,1,2,3,-5,12916323731298582,-8,-6119317785085377,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,4,-6,-5439393586742557,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,4,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L17947S20O0
namespace FifthStrict.CloudRoute.Crop.P270L17972S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,7,9,5,1,6,4,2,1,4,1,1,5,1,0,0] [0],.land 270 17972 3 0],[0,1,-9,381516857969153]⟩
def localLedger : Ledger := fun key => if key = (270,17972,3,0) then some [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(381516857969153,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17972S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,5,1,4,0] [0],.corner [1,72057594037927936,5,2,5,1,4,0,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,4,7,2,2,5,1,1,1,1,0,0] [0]],[0,0,0,0,1,-8,-6799241983428197,-2,118493482346476374,2,0,1,-8,-6799241983428197,-2,118493482346476374,-5,8879972565267775,0,-5,9149062643003162,-3,10611356628042660,-2,116724922908469264]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18033S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,5,1,11,4,2,2,5,1,1,1,1,0,0] [0],.land 270 18033 2 0,.corner [1,72057594037927936,5,9,2,5,1,4,0] [0]],[0,1,-7,6826081455623487,2,-5,10533121130277650]⟩
def localLedger : Ledger := fun key => if key = (270,18033,2,0) then some [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10533121130277650),(-16318180760227671,-13598483966856393),(6826081455623487,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18033S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,1,4,7,0] [0],.land 270 18033 4 0],[0,1,-7,6704479221652901,0,-5,10024166814372719]⟩
def localLedger : Ledger := fun key => if key = (270,18033,4,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10024166814372719),(-21757574346970227,-19037877553598949),(6704479221652901,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18033S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,8,1,4,7,2,2,5,1,1,1,1,0,0] [2,0,0],.corner [1,72057594037927936,7,9,2,8,1,11,4,7,2,2,5,1,1,1,1,0,0] [10,6,0,2,5,0,12,8,1,9,0,0,0,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,8,1,4,7,0] [0]],[0,1,2,-1,17685594380071100,-3,10611356628042660,3,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18033S6O0
namespace FifthStrict.CloudRoute.Crop.P270L18037S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,6,4,0,2,2,5,1,1,1,1,0,0] [0],.land 270 18037 2 0],[0,1,2,-9,51603325394321,0,-7,12909034385085706,-5,8947202660793132]⟩
def localLedger : Ledger := fun key => if key = (270,18037,2,0) then some [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8947202660793132,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12909034385085706),(-6799241983428197,-5439393586742557),(51603325394321,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18037S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18037S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.land 270 18037 4 0],[0,1,-5,8687669942042965]⟩
def localLedger : Ledger := fun key => if key = (270,18037,4,0) then some [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8687669942042965,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18037S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 18042 0 0,.corner [1,72057594037927936,7,9,2,10,1,6,4,7,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,12913763524982415]⟩
def localLedger : Ledger := fun key => if key = (270,18042,0,0) then some [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12913763524982415),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18042S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,62070259690871552,5,9,2,1,6,4,0,9987334347056384,4,9,1,6,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18042S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [6,0,0],.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,6,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,5,1,6,4,12,1,4,0] [0],.land 270 18042 4 0,.corner [1,72057594037927936,8,9,2,5,1,11,6,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,6,4,1,5,0] [0]],[0,1,2,3,4,5,-9,3928400603538677,-8,-7873060282596072,1,-7,9178612741742177,-7,8746890475703036,6,-6,-12805091305685994,6,-5,10723048374915000,-5,10324781008635788,-4,-19589964464431073]⟩
def localLedger : Ledger := fun key => if key = (270,18042,4,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19589964464431073,-19037877553598949),(10324781008635788,10723048374915000),(-13598483966856393,-12805091305685994),(8746890475703036,9178612741742177),(-7873060282596072,-5439393586742557),(0,3928400603538677)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18042S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.land 270 18042 6 0],[0,1,-5,8685233674788543]⟩
def localLedger : Ledger := fun key => if key = (270,18042,6,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8685233674788543,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18042S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0061 : List (Ledger × CropRoute.Packet × Box) := [(P270L17947S16O0.localLedger,P270L17947S16O0.packet,P270L17947S16O0.box),(P270L17947S17O0.localLedger,P270L17947S17O0.packet,P270L17947S17O0.box),(P270L17947S18O0.localLedger,P270L17947S18O0.packet,P270L17947S18O0.box),(P270L17947S19O0.localLedger,P270L17947S19O0.packet,P270L17947S19O0.box),(P270L17947S20O0.localLedger,P270L17947S20O0.packet,P270L17947S20O0.box),(P270L17972S3O0.localLedger,P270L17972S3O0.packet,P270L17972S3O0.box),(P270L18033S0O0.localLedger,P270L18033S0O0.packet,P270L18033S0O0.box),(P270L18033S2O0.localLedger,P270L18033S2O0.packet,P270L18033S2O0.box),(P270L18033S4O0.localLedger,P270L18033S4O0.packet,P270L18033S4O0.box),(P270L18033S6O0.localLedger,P270L18033S6O0.packet,P270L18033S6O0.box),(P270L18037S2O0.localLedger,P270L18037S2O0.packet,P270L18037S2O0.box),(P270L18037S4O0.localLedger,P270L18037S4O0.packet,P270L18037S4O0.box),(P270L18042S0O0.localLedger,P270L18042S0O0.packet,P270L18042S0O0.box),(P270L18042S2O0.localLedger,P270L18042S2O0.packet,P270L18042S2O0.box),(P270L18042S4O0.localLedger,P270L18042S4O0.packet,P270L18042S4O0.box),(P270L18042S6O0.localLedger,P270L18042S6O0.packet,P270L18042S6O0.box)]
private theorem batchOK_Part0270Block0061 : CropRoute.batchPackets batchRows_Part0270Block0061 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L17947S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S16O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S17O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S18O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S19O0
namespace FifthStrict.CloudRoute.Crop.P270L17947S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17947S20O0
namespace FifthStrict.CloudRoute.Crop.P270L17972S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17972S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18033S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18033S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18033S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18033S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18033S6O0
namespace FifthStrict.CloudRoute.Crop.P270L18037S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18037S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18037S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18037S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18042S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18042S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18042S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18042S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0061 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0061 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18042S6O0
