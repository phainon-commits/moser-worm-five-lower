import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L4963S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,7,4,12,1,5,0] [0],.land 783 4963 2 0,.corner [1,72057594037927936,5,9,1,7,8,12,0] [0],.corner [1,72057594037927936,5,9,1,7,4,12,0] [6,0,0]],[0,1,-9,532011304845187,2,-7,14927394975973802,3,-6,-7563802779928151]⟩
def localLedger : Ledger := fun key => if key = (783,4963,2,0) then some [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,13454503886769356),(-10878787173485114,-7563802779928151),(12916323731298582,14927394975973802),(-8159090380113836,-5439393586742557),(532011304845187,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4963S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,7,4,12,1,3,0] [0],.corner [1,72057594037927936,6,9,6,1,7,4,12,1,3,0] [0],.corner [1,72057594037927936,7,9,10,1,7,8,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,7,8,4,0] [0],.corner [1,72057594037927936,5,9,1,7,4,12,0] [0],.corner [1,72057594037927936,5,9,1,7,4,12,0] [6,10,0,0,0]],[0,1,-9,2152720621883097,2,-7,15069044353181679,3,-6,-8159090380113836,4,-3,10611356628042660,5,-2,442139859501777517]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4963S3O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,7,4,12,1,3,0] [0],.corner [1,72057594037927936,6,9,6,1,7,4,12,1,3,0] [0],.corner [1,72057594037927936,7,9,10,1,7,8,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,7,8,4,0] [0],.corner [1,72057594037927936,5,9,1,7,4,12,0] [0]],[0,1,-9,2152720621883097,2,-7,15069044353181679,3,-6,-8159090380113836,4,-3,10611356628042660,0,1,-9,2152720621883097,2,-7,15069044353181679,3,-6,-8159090380113836,4,-3,10611356628042660,-2,442139859501777517]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4963S4O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,10,1,7,8,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,2,6,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,1,7,4,12,0] [0],.corner [1,72057594037927936,6,9,10,1,7,4,12,1,3,0] [0],.corner [1,72057594037927936,6,9,2,1,7,4,12,1,3,0] [0]],[0,1,-9,2152720621883097,0,-7,15069044353181679,2,-6,-8159090380113836,2,-3,10611356628042660,3,4,-9,2152720621883097,0,-7,15069044353181679,2,-6,-8159090380113836,2,-3,10611356628042660,-2,442139859501777517]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4963S5O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,7,4,12,0] [6,10,0,5,0,0,0],.corner [1,72057594037927936,6,9,10,1,7,4,12,2,0,3,1,1,10,1,0,0] [0],.land 783 4963 6 0,.corner [1,72057594037927936,5,9,1,7,4,12,0] [0]],[0,1,2,-9,892638666302745,3,-7,15309388855215487,3,-6,-6853309858682599,-4,-14707266952523276]⟩
def localLedger : Ledger := fun key => if key = (783,4963,6,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-14707266952523276,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-6853309858682599),(12916323731298582,15309388855215487),(-8159090380113836,-5439393586742557),(892638666302745,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4963S6O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,6,10,1,4,0,2,0,3,1,1,6,1,0,0] [0],.land 783 5029 1 0],[0,1,-7,8635111853527641]⟩
def localLedger : Ledger := fun key => if key = (783,5029,1,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8635111853527641,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S1O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,2,10,1,8,0] [0],.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,5,2,10,1,4,8,0] [0],.corner [1,72057594037927936,6,2,10,1,7,8,5,1,1,0] [0]],[0,1,1,1,1,1,2,-4,-19717801751941769,-3,6632097892526662,1,-1,10021836815373623,-4,-20397725950284588,-3,6189958033024885,3,-7,15069044353181679,1,-1,10611356628042660,-3,5305678314021330,1,-1,11790396253380733,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L5029S2O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,10,1,8,0,0] [0],.land 783 5029 3 0,.corner [1,72057594037927936,7,2,10,1,7,8,5,0,1,1,0] [0]],[0,1,-9,39844967199212,2,-7,14145741577736094]⟩
def localLedger : Ledger := fun key => if key = (783,5029,3,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14145741577736094),(-5439393586742557,-2719696793371279),(39844967199212,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S3O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,6,10,1,4,0,2,0,3,1,1,6,1,0,0] [0],.land 783 5029 4 0],[0,1,-7,8708163842363292]⟩
def localLedger : Ledger := fun key => if key = (783,5029,4,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8708163842363292,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S4O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,10,1,8,0,0] [0],.land 783 5029 5 0],[0,1,0,2,-9,1303253101320354,0,-7,13944409057114422,0,-6,-14347788909690622,-5,9747694796416116,-4,-20988601644131314]⟩
def localLedger : Ledger := fun key => if key = (783,5029,5,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-20988601644131314,-19037877553598949),(9747694796416116,10763603109415485),(-16318180760227671,-14347788909690622),(12916323731298582,13944409057114422),(-5439393586742557,-2719696793371279),(1303253101320354,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S5O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,6,10,1,4,8,0,2,0,3,1,1,6,1,0,0] [0],.land 783 5029 6 0],[0,1,-7,8905610296938500]⟩
def localLedger : Ledger := fun key => if key = (783,5029,6,0) then some [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8905610296938500,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S6O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 5029 9 0,.corner [1,72057594037927936,6,2,10,1,7,8,5,1,1,0] [0]],[0,1,-7,14712600655633964]⟩
def localLedger : Ledger := fun key => if key = (783,5029,9,0) then some [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14712600655633964),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5029S9O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,6,1,11,4,0,1,1,0] [6,0,2,0,0],.corner [3,43167754028216064,7,12,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0,3751767893045248,6,4,0,2,10,1,11,2,0,3,1,1,0,1,0,0,25138072116666624,7,11,4,12,0,2,10,1,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,6,2,6,1,11,4,0,1,1,0] [0]],[0,1,2,-5,6458161865649291,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L5173S0O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,6,1,11,4,8,0,2,0,3,1,1,6,1,0,0] [0],.land 783 5173 2 0],[0,1,-7,4309438999083418]⟩
def localLedger : Ledger := fun key => if key = (783,5173,2,0) then some [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4309438999083418,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5173S2O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,1,11,4,8,1,2,0] [0],.land 783 5173 3 0],[0,1,-7,4560211676126394]⟩
def localLedger : Ledger := fun key => if key = (783,5173,3,0) then some [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4560211676126394,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5173S3O0
namespace FifthStrict.CloudRoute.Crop.P783L5174S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 5174 0 0,.corner [1,72057594037927936,8,9,0,2,1,11,7,8,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,-7,12812929730765441]⟩
def localLedger : Ledger := fun key => if key = (783,5174,0,0) then some [(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12812929730765441),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L5174S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0042 : List (Ledger × CropRoute.Packet × Box) := [(P783L4963S2O0.localLedger,P783L4963S2O0.packet,P783L4963S2O0.box),(P783L4963S3O0.localLedger,P783L4963S3O0.packet,P783L4963S3O0.box),(P783L4963S4O0.localLedger,P783L4963S4O0.packet,P783L4963S4O0.box),(P783L4963S5O0.localLedger,P783L4963S5O0.packet,P783L4963S5O0.box),(P783L4963S6O0.localLedger,P783L4963S6O0.packet,P783L4963S6O0.box),(P783L5029S1O0.localLedger,P783L5029S1O0.packet,P783L5029S1O0.box),(P783L5029S2O0.localLedger,P783L5029S2O0.packet,P783L5029S2O0.box),(P783L5029S3O0.localLedger,P783L5029S3O0.packet,P783L5029S3O0.box),(P783L5029S4O0.localLedger,P783L5029S4O0.packet,P783L5029S4O0.box),(P783L5029S5O0.localLedger,P783L5029S5O0.packet,P783L5029S5O0.box),(P783L5029S6O0.localLedger,P783L5029S6O0.packet,P783L5029S6O0.box),(P783L5029S9O0.localLedger,P783L5029S9O0.packet,P783L5029S9O0.box),(P783L5173S0O0.localLedger,P783L5173S0O0.packet,P783L5173S0O0.box),(P783L5173S2O0.localLedger,P783L5173S2O0.packet,P783L5173S2O0.box),(P783L5173S3O0.localLedger,P783L5173S3O0.packet,P783L5173S3O0.box),(P783L5174S0O0.localLedger,P783L5174S0O0.packet,P783L5174S0O0.box)]
private theorem batchOK_Part0783Block0042 : CropRoute.batchPackets batchRows_Part0783Block0042 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L4963S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4963S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4963S3O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4963S4O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4963S5O0
namespace FifthStrict.CloudRoute.Crop.P783L4963S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4963S6O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S1O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S2O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S3O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S4O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S5O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S6O0
namespace FifthStrict.CloudRoute.Crop.P783L5029S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5029S9O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5173S0O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5173S2O0
namespace FifthStrict.CloudRoute.Crop.P783L5173S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5173S3O0
namespace FifthStrict.CloudRoute.Crop.P783L5174S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0042 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0042 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L5174S0O0
