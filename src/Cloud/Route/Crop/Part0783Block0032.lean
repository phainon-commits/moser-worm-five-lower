import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L3744S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,11,8,5,2,0,3,1,1,2,1,0,0] [0],.land 783 3744 0 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,13722254774119550,-5,8966488875837383]⟩
def localLedger : Ledger := fun key => if key = (783,3744,0,0) then some [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-21757574346970227,-20397725950284588),(8966488875837383,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,13722254774119550),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,11,8,4,2,0,3,1,1,2,1,0,0] [0],.land 783 3744 1 0,.corner [1,72057594037927936,5,9,2,1,11,8,0] [10,2,0,0,0]],[0,1,2,-7,14060988156204624,-5,8714741259547075]⟩
def localLedger : Ledger := fun key => if key = (783,3744,1,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8714741259547075,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14060988156204624),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,7,8,4,2,0,3,1,1,2,1,0,0] [0],.land 783 3744 2 0],[0,1,0,2,0,-9,3537578948451406,0,-7,13718002655495371,-7,13150002185307940,0,-6,-15276314419552077,-5,10279427958948317,-4,-21574602101309418]⟩
def localLedger : Ledger := fun key => if key = (783,3744,2,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21574602101309418,-20397725950284588),(10279427958948317,10763603109415485),(-16318180760227671,-15276314419552077),(13150002185307940,13718002655495371),(-6799241983428197,-5439393586742557),(2152720621883097,3537578948451406)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3744 6 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,-5,10505464705109953]⟩
def localLedger : Ledger := fun key => if key = (783,3744,6,0) then some [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10505464705109953),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3744 8 0,.corner [1,72057594037927936,5,9,2,1,11,8,0] [0]],[0,1,-7,14714083600919264]⟩
def localLedger : Ledger := fun key => if key = (783,3744,8,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14714083600919264),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S8O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3744 9 0,.corner [1,72057594037927936,5,9,2,1,11,8,0] [0]],[0,1,-7,14750152750190890]⟩
def localLedger : Ledger := fun key => if key = (783,3744,9,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14750152750190890),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S9O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,11,7,8,4,2,0,3,1,1,2,1,0,0] [0],.land 783 3744 10 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,14002339039265274,2,-6,-14156967430311262,-5,9898854334885119]⟩
def localLedger : Ledger := fun key => if key = (783,3744,10,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9898854334885119,10763603109415485),(-16318180760227671,-14156967430311262),(12916323731298582,14002339039265274),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3744S10O0
namespace FifthStrict.CloudRoute.Crop.P783L3752S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,6,1,11,4,9,2,1,4,1,1,1,1,0,0] [0],.land 783 3752 0 0,.corner [1,72057594037927936,4,2,6,1,4,0] [0]],[0,1,-7,11407572459845222,2,-5,11650875646690227]⟩
def localLedger : Ledger := fun key => if key = (783,3752,0,0) then some [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11650875646690227),(-17678029156913310,-16318180760227671),(11407572459845222,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3752S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10021836815373623),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,6,1,4,8,0] [0],.land 783 3757 0 0],[0,1,-7,13175735393290765]⟩
def localLedger : Ledger := fun key => if key = (783,3757,0,0) then some [(9432317002704587,10021836815373623),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(13175735393290765,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3757S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10021836815373623),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,6,1,4,8,0] [0],.land 783 3757 1 0],[0,1,-7,13608671109213503]⟩
def localLedger : Ledger := fun key => if key = (783,3757,1,0) then some [(9432317002704587,10021836815373623),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(13608671109213503,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3757S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3757 2 0,.corner [1,72057594037927936,5,9,1,11,8,5,0] [0]],[0,1,-7,16239576013195456]⟩
def localLedger : Ledger := fun key => if key = (783,3757,2,0) then some [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,16239576013195456),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3757S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3757 8 0,.corner [1,72057594037927936,6,9,1,11,7,8,5,2,0,3,1,1,1,1,0,0] [0]],[0,1,-7,17053042839200909]⟩
def localLedger : Ledger := fun key => if key = (783,3757,8,0) then some [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,17053042839200909),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3757S8O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,57939632987800320,6,4,9,2,10,1,11,2,0,3,1,1,9,1,0,0,14117961050127616,4,9,1,11,4,0] [0],.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,5,9,10,1,7,8,0] [0],.land 783 3757 15 0,.corner [1,72057594037927936,5,9,1,7,8,4,0] [0]],[0,1,2,3,-9,2473942567465074,4,-7,16005511330482055,4,-6,-14581904753295790,-5,11968133704024177,-4,-21455846142303331]⟩
def localLedger : Ledger := fun key => if key = (783,3757,15,0) then some [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21455846142303331,-20397725950284588),(11968133704024177,12916323731298582),(-16318180760227671,-14581904753295790),(15069044353181679,16005511330482055),(-6799241983428197,-5439393586742557),(2473942567465074,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3757S15O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,1,7,4,0] [0],.corner [2,57939632987800320,6,4,9,2,10,1,11,2,0,3,1,1,9,1,0,0,14117961050127616,4,9,1,11,4,0] [0]],[0,1,-1,10611356628042660,0,1,-1,10611356628042660,-2,447445537815798847,0,1,-1,10611356628042660,0,1,-1,10611356628042660,-2,450982656691813067,-2,449214097253805957]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3757S17O0
namespace FifthStrict.CloudRoute.Crop.P783L3795S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(437718460906759741,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,6,1,11,4,12,2,2,5,1,1,1,1,0,0] [0],.land 783 3795 0 0,.corner [5,630587589539840,6,9,6,10,1,11,4,2,2,5,1,1,1,1,0,0,33302740342080768,6,9,6,10,1,11,8,2,2,5,1,1,1,1,0,0,3061464957936640,6,9,6,1,11,7,8,2,1,4,1,1,1,1,0,0,6488286930012416,5,9,6,1,7,4,0,28574514218358272,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,-7,11867254513522958,2,-5,11209736173686271]⟩
def localLedger : Ledger := fun key => if key = (783,3795,0,0) then some [(9432317002704587,10611356628042660),(437718460906759741,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11209736173686271),(-17678029156913310,-16318180760227671),(11867254513522958,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3795S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3795S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,6,1,11,4,12,2,2,5,1,1,1,1,0,0] [0],.land 783 3795 1 0,.corner [5,630587589539840,6,9,6,10,1,11,4,2,2,5,1,1,1,1,0,0,33302740342080768,6,9,6,10,1,11,8,2,2,5,1,1,1,1,0,0,3061464957936640,6,9,6,1,11,7,8,2,1,4,1,1,1,1,0,0,6488286930012416,5,9,6,1,7,4,0,28574514218358272,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,-7,11577949038068201,2,-5,11300562609243258]⟩
def localLedger : Ledger := fun key => if key = (783,3795,1,0) then some [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11300562609243258),(-16318180760227671,-13598483966856393),(11577949038068201,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3795S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0032 : List (Ledger × CropRoute.Packet × Box) := [(P783L3744S0O0.localLedger,P783L3744S0O0.packet,P783L3744S0O0.box),(P783L3744S1O0.localLedger,P783L3744S1O0.packet,P783L3744S1O0.box),(P783L3744S2O0.localLedger,P783L3744S2O0.packet,P783L3744S2O0.box),(P783L3744S6O0.localLedger,P783L3744S6O0.packet,P783L3744S6O0.box),(P783L3744S8O0.localLedger,P783L3744S8O0.packet,P783L3744S8O0.box),(P783L3744S9O0.localLedger,P783L3744S9O0.packet,P783L3744S9O0.box),(P783L3744S10O0.localLedger,P783L3744S10O0.packet,P783L3744S10O0.box),(P783L3752S0O0.localLedger,P783L3752S0O0.packet,P783L3752S0O0.box),(P783L3757S0O0.localLedger,P783L3757S0O0.packet,P783L3757S0O0.box),(P783L3757S1O0.localLedger,P783L3757S1O0.packet,P783L3757S1O0.box),(P783L3757S2O0.localLedger,P783L3757S2O0.packet,P783L3757S2O0.box),(P783L3757S8O0.localLedger,P783L3757S8O0.packet,P783L3757S8O0.box),(P783L3757S15O0.localLedger,P783L3757S15O0.packet,P783L3757S15O0.box),(P783L3757S17O0.localLedger,P783L3757S17O0.packet,P783L3757S17O0.box),(P783L3795S0O0.localLedger,P783L3795S0O0.packet,P783L3795S0O0.box),(P783L3795S1O0.localLedger,P783L3795S1O0.packet,P783L3795S1O0.box)]
private theorem batchOK_Part0783Block0032 : CropRoute.batchPackets batchRows_Part0783Block0032 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L3744S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S8O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S9O0
namespace FifthStrict.CloudRoute.Crop.P783L3744S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3744S10O0
namespace FifthStrict.CloudRoute.Crop.P783L3752S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3752S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S8O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S15O0
namespace FifthStrict.CloudRoute.Crop.P783L3757S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3757S17O0
namespace FifthStrict.CloudRoute.Crop.P783L3795S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3795S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3795S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0032 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0032 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3795S1O0
