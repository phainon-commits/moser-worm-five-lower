import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P782L1269S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,6,7,1,4,0] [0],.land 782 1269 1 0,.corner [1,72057594037927936,6,9,6,7,1,4,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,2296159909726877,2,-5,15254485292014228]⟩
def localLedger : Ledger := fun key => if key = (782,1269,1,0) then some [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15254485292014228),(-21757574346970227,-10878787173485114),(2296159909726877,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1269S1O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [2,0,0],.corner [1,72057594037927936,5,9,6,10,1,4,0] [0],.corner [1,72057594037927936,6,9,6,7,10,1,4,1,5,0] [0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,2,0,3,1,1,6,1,0,0] [2,0,0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [2,6,0,5,0,1,8,0,0,0,0]],[0,0,1,-3,5305678314021330,0,-1,11790396253380733,0,0,0,2,0,-9,1076360310941548,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,4,0,0,5,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-16318180760227671,0,4,0,0,2,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,6,0,-1,14148475504056880,-4,-16318180760227671,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [2,10,0,6,5,0,0,0,0]],[0,0,0,0,1,2,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,3,0,-9,1076360310941548,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,0,0,0,4,2,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,4,3,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-16318180760227671,0,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,0,0,5,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-16318180760227671,-2,346637649849393573]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,0] [0],.corner [1,72057594037927936,5,0,6,1,8,5,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,0,0,2,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-16318180760227671,3,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S4O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1269 5 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,15338014455022994]⟩
def localLedger : Ledger := fun key => if key = (782,1269,5,0) then some [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1269S5O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,8,4,0] [6,2,0,0,0],.corner [1,72057594037927936,7,9,10,1,8,4,5,12,1,1,0] [0],.corner [1,72057594037927936,7,0,2,10,1,8,4,12,2,2,5,1,1,1,1,0,0] [6,0,0],.corner [1,72057594037927936,8,0,2,6,10,1,8,4,12,2,2,6,1,1,10,1,0,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,2,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-4,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,3,-6,-5439393586742557,4,0,-1,14148475504056880,3,-6,-5439393586742557,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S6O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,6,7,1,4,5,2,1,4,1,1,7,1,0,0] [6,0,2,5,0,0,0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [2,0,0]],[0,1,-3,3537118876014220,0,-1,14148475504056880,2,-4,-5439393586742557,3,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S7O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,2,10,1,4,5,2,2,5,1,1,10,1,0,0] [5,0,6,10,0,12,0,0,0],.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [2,0,0]],[0,1,1,1,2,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,0,1,1,1,2,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,-2,346637649849393573]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S8O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,2,10,1,4,5,2,2,5,1,1,10,1,0,0] [5,0,6,10,0,12,0,1,2,0,0,0,0],.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [2,6,0,0,0],.corner [1,72057594037927936,8,9,0,6,10,1,8,4,5,2,3,7,1,1,1,1,0,0] [0],.corner [2,40884644943052800,5,9,10,1,4,5,0,31172949094875136,5,9,6,1,4,5,0] [0]],[0,1,1,1,2,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,4,1,5,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S9O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,6,7,10,1,4,12,1,5,0] [0],.corner [1,72057594037927936,6,9,6,7,1,4,12,1,4,0] [0],.corner [2,59624303701841152,7,12,9,2,10,1,11,4,0,12433290336086784,5,9,7,1,4,12,0] [0],.corner [2,46833882691742464,6,4,12,9,6,7,1,0,25223711346185472,5,9,7,1,4,12,0] [6,0,2,9,0,10,8,0,1,5,0,0,0,5,0,0,0],.corner [1,72057594037927936,6,9,6,7,1,4,12,1,3,0] [0],.corner [1,72057594037927936,7,9,6,7,1,8,4,12,1,6,0] [0],.corner [1,72057594037927936,7,9,6,7,1,4,5,12,1,3,0] [0],.corner [1,72057594037927936,6,9,6,7,1,4,12,1,3,0] [6,0,2,9,0,10,0,0,0]],[0,0,0,0,1,0,-9,1076360310941548,2,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,3,2,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,0,4,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,0,0,0,0,1,0,-9,1076360310941548,5,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,0,6,5,-5,12916323731298582,-8,-6119317785085377,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,0,0,0,7,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,8,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,-2,346637649849393573]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S10O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,12,0] [0],.corner [1,72057594037927936,7,9,6,7,1,8,4,12,1,6,0] [0],.corner [1,72057594037927936,7,9,6,7,10,1,4,12,1,5,0] [0],.corner [2,62140149027924992,6,4,12,9,6,7,1,0,9917445010002944,5,9,6,1,4,12,0] [6,0,2,9,0,10,5,0,0,0,0],.corner [1,72057594037927936,5,9,6,1,4,12,0] [6,0,2,9,0,10,0,0,0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,2,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,0,0,0,3,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,4,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,5,0,-1,14148475504056880,5,-4,-5439393586742557,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S11O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1269 12 0,.corner [1,72057594037927936,5,9,0,10,1,4,0] [0]],[0,1,-5,14816823318498542]⟩
def localLedger : Ledger := fun key => if key = (782,1269,12,0) then some [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1269S12O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,8,4,5,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,12,0] [6,0,0],.corner [1,72057594037927936,9,9,0,6,10,1,8,4,5,12,2,2,6,1,1,10,1,0,2,2,5,1,1,9,1,0,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,2,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-5439393586742557,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,3,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S13O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,6,1,4,0] [0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [2,0,0]],[0,1,-3,3537118876014220,0,-1,14148475504056880,2,-4,-16318180760227671,1,-2,374934600857507334]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S14O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,6,10,1,8,4,5,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,1,5,0] [2,0,0],.corner [1,72057594037927936,6,9,6,10,1,4,5,1,4,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,1,4,0] [2,0,0]],[0,1,2,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,0,1,4,1,1,3,1,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,1,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,1,-1,14148475504056880,-4,-5439393586742557,-2,374934600857507334]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S15O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,5,9,6,10,1,4,0] [0],.corner [1,72057594037927936,7,9,6,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,6,10,1,4,8,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,2,1,4,1,1,10,1,0,0] [2,0,0],.corner [1,72057594037927936,5,9,6,1,8,5,0] [0]],[0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,2,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,0,3,0,0,4,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,-4,-5439393586742557,0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,0,-1,11790396253380733,2,-6,-16318180760227671,-3,3537118876014220,0,-1,14148475504056880,5,-4,-5439393586742557,-2,389083076361564214]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1269S16O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0782Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P782L1269S1O0.localLedger,P782L1269S1O0.packet,P782L1269S1O0.box),(P782L1269S2O0.localLedger,P782L1269S2O0.packet,P782L1269S2O0.box),(P782L1269S3O0.localLedger,P782L1269S3O0.packet,P782L1269S3O0.box),(P782L1269S4O0.localLedger,P782L1269S4O0.packet,P782L1269S4O0.box),(P782L1269S5O0.localLedger,P782L1269S5O0.packet,P782L1269S5O0.box),(P782L1269S6O0.localLedger,P782L1269S6O0.packet,P782L1269S6O0.box),(P782L1269S7O0.localLedger,P782L1269S7O0.packet,P782L1269S7O0.box),(P782L1269S8O0.localLedger,P782L1269S8O0.packet,P782L1269S8O0.box),(P782L1269S9O0.localLedger,P782L1269S9O0.packet,P782L1269S9O0.box),(P782L1269S10O0.localLedger,P782L1269S10O0.packet,P782L1269S10O0.box),(P782L1269S11O0.localLedger,P782L1269S11O0.packet,P782L1269S11O0.box),(P782L1269S12O0.localLedger,P782L1269S12O0.packet,P782L1269S12O0.box),(P782L1269S13O0.localLedger,P782L1269S13O0.packet,P782L1269S13O0.box),(P782L1269S14O0.localLedger,P782L1269S14O0.packet,P782L1269S14O0.box),(P782L1269S15O0.localLedger,P782L1269S15O0.packet,P782L1269S15O0.box),(P782L1269S16O0.localLedger,P782L1269S16O0.packet,P782L1269S16O0.box)]
private theorem batchOK_Part0782Block0002 : CropRoute.batchPackets batchRows_Part0782Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P782L1269S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S1O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S4O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S5O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S6O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S7O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S8O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S9O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S10O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S11O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S12O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S13O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S14O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S15O0
namespace FifthStrict.CloudRoute.Crop.P782L1269S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1269S16O0
